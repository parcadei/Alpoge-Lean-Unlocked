import P.AlgebraicRatioApproximation_M81238
import P.ExistsIntegralAdjointSeparator_M92333
import P.DifferentialHeightData_M96404
import P.ExistsBoundedIndexSpanningFamily_M39966
import P.WedgeDerivativePullbackSmul_M76441
import P.ExistsMonicAnnihilatorOfCommute_M12687
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module
section
variable {A B : Type} [Field A] [Field B] [Algebra A B] {ι κ μ : Type} [Fintype ι]
variable (A) in
theorem exists_commuting_bezout_relation (y : ι → B) : ∃ (κ : Type) (s : Finset κ) (c : κ → B) (φ : κ → B →ₗ[A] A),
    ∀ i, y i = ∑ k ∈ s, c k * algebraMap A B (φ k (y i)) := by
  classical
  have b := Basis.ofVectorSpace A B
  exact ⟨_, Finset.univ.biUnion fun i => (b.repr (y i)).support, b, b.coord, fun i =>
    (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
        (by simp [Algebra.smul_def, mul_comm]))⟩
theorem linear_map_algebra_map_mul (φ : B →ₗ[A] A) (a : A) (x : B) : φ (algebraMap A B a * x) = a * φ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem span_iff_linear_projections_mem {V : Submodule A (ι → A)} {y : ι → B} :
    y ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A))) ↔ ∀ φ : B →ₗ[A] A, φ ∘ y ∈ V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ V) (funext fun i => ((mul_comm _ _).trans (linear_map_algebra_map_mul φ (x i) 1).symm).trans
        (congrArg φ (mul_one _)))).mp (V.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_zero)).mpr V.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_add _ _)).mpr (V.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft A c)
  · obtain ⟨κ, s, c, φ, e⟩ := exists_commuting_bezout_relation A y
    rw [show y = ∑ k ∈ s, c k • (algebraMap A B ∘ (φ k ∘ y)) from funext fun i => (e i).trans (by simp)]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (φ k), rfl⟩)
theorem mem_of_base_change_mem_span {V : Submodule A (ι → A)} {x : ι → A}
    (h : algebraMap A B ∘ x ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A)))) : x ∈ V := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap A B).injective)
  exact (congrArg (· ∈ V) (funext fun i => LinearMap.congr_fun e (x i))).mp (span_iff_linear_projections_mem.1 h φ)
theorem map_sum_mul_of_mem_subfield (φ : B →ₗ[A] A) (M : Matrix κ ι A) (y : ι → B) : φ ∘ (M.map (algebraMap A B) *ᵥ y) = M *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mulVec, dotProduct, linear_map_algebra_map_mul]
theorem map_mul_rational (φ : B →ₗ[A] A) (M : Matrix κ ι A) (X : Matrix ι μ B) : (M.map (algebraMap A B) * X).map φ = M * X.map φ :=
  Matrix.ext fun i j => by simp [mul_apply, linear_map_algebra_map_mul]
theorem map_mul_algebra_map_matrix (φ : B →ₗ[A] A) (X : Matrix μ ι B) (M : Matrix ι κ A) : (X * M.map (algebraMap A B)).map φ = X.map φ * M :=
  Matrix.ext fun i j => by simp [mul_apply, mul_comm (X _ _), linear_map_algebra_map_mul, mul_comm (φ _)]
end

variable {n m : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {V N I : polynomial_base n K} {x y a b : complex_coordinate_condition n K} {g ε ε' X : transform_compatible n K}
theorem lie_compatible_iff_le_normalizer : x ∈ exists_spanning_field_generators L V ↔ ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by
  simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_mul_vec_eq_neg_swap b, neg_mem_iff]
theorem normalizer_eq_top_iff_1 : exists_spanning_field_generators L V = ⊤ ↔ ∀ x, ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by simp only [Submodule.eq_top_iff', lie_compatible_iff_le_normalizer]
theorem spanning_generators_lie_subalgebra : Lie.Sub L (exists_spanning_field_generators L V) := fun x u y v => lie_compatible_iff_le_normalizer.2 fun b w => by
  rw [Lie.exists_integral_commutator_expansion, ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem (lie_compatible_iff_le_normalizer.1 u _ (lie_compatible_iff_le_normalizer.1 v b w)) (lie_compatible_iff_le_normalizer.1 v _ (lie_compatible_iff_le_normalizer.1 u b w))
theorem mem_idempotent_range_iff_fixed (i : ε * ε = ε) : x ∈ LinearMap.range ε.mulVecLin ↔ ε *ᵥ x = x :=
  ⟨fun ⟨y, e⟩ => by rw [← e, mulVecLin_apply, mulVec_mulVec, i], fun e => ⟨x, e⟩⟩
theorem ad_mul_vec_coordinates (c : ε ∈ eval_two_relation_of_algebraic_coefficients L K) (x y : complex_coordinate_condition n K) : ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [mulVec_mulVec, chain_matrix_conditions_iff_descends.1 c, mulVec_mulVec]
theorem centroid_ad_apply (c : ε ∈ eval_two_relation_of_algebraic_coefficients L K) (x y : complex_coordinate_condition n K) : ad L K (ε *ᵥ x) *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [ad_rat_cast c, ← mulVec_mulVec, ad_mul_vec_coordinates c]
theorem coordinate_polynomial_base_change (c : ε ∈ eval_two_relation_of_algebraic_coefficients L K) (i : ε * ε = ε) (h : is_lie_invariant L (LinearMap.range ε.mulVecLin)) (z : V ≠ ⊥)
    (l : V ≤ LinearMap.range ε.mulVecLin) (k : ∀ x, ε *ᵥ x ∈ exists_spanning_field_generators L V) : V = LinearMap.range ε.mulVecLin :=
  l.antisymm (h.2 ⟨z, normalizer_eq_top_iff_1.2 fun x b u => by
    have := lie_compatible_iff_le_normalizer.1 (k x) b u
    rwa [centroid_ad_apply c, (mem_idempotent_range_iff_fixed i).1 (l u)] at this⟩ l)
theorem the_104 {S : Set (transform_compatible n K)} (h : ∀ g ∈ S, ∀ v ∈ V, g *ᵥ v ∈ V) (m : g ∈ Algebra.adjoin K S) : ∀ v ∈ V, g *ᵥ v ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c u
  | add a b _ _ p q => exact fun v u => by rw [add_mulVec]; exact add_mem (p v u) (q v u)
  | mul a b _ _ p q => exact fun v u => by rw [← mulVec_mulVec]; exact p _ (q v u)
theorem matrix_norm_condition_map {R S : Type} [CommRing R] [CommRing S] {L' : IntegralLieBracket m} (f : R →+* S) {P : Matrix (Fin n) (Fin m) R} (l : rectangular_matrix_condition L' L P) :
    rectangular_matrix_condition L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * matrix_to_derivation_polynomial L' S (Pi.single i 1) = matrix_to_derivation_polynomial L S (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec_1] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [ad_eq_structure_matrix, ad_eq_structure_matrix, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
variable [CharZero K]
theorem map_minpoly_matrix {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {a b : Type} (A : Matrix a b ℚ) : (minpoly_eq_of_monic_irreducible K A).map f = minpoly_eq_of_monic_irreducible K' A :=
  Matrix.ext fun _ _ => map_ratCast f _
theorem homogeneous_substitution_comp {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (x : complex_coordinate_condition n ℚ) : f ∘ exists_homogeneous_polynomial_over_algebra K x = exists_homogeneous_polynomial_over_algebra K' x :=
  funext fun _ => map_ratCast f _
theorem coeff_ratio_map {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (c : X ∈ eval_two_relation_of_algebraic_coefficients L K) : X.map f ∈ eval_two_relation_of_algebraic_coefficients L K' := mem_of_commute_ad fun x => by
  rw [← map_minpoly_matrix f, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_base_change_1, chain_matrix_conditions_iff_descends.1 c]
theorem mem_span_complexified_matrices_1 (h : X ∈ eval_two_relation_of_algebraic_coefficients L K) : X ∈ Submodule.span K (minpoly_eq_of_monic_irreducible K '' (eval_two_relation_of_algebraic_coefficients L ℚ : Set (transform_compatible n ℚ))) := by
  obtain ⟨κ, s, c, φ, e⟩ := exists_commuting_bezout_relation ℚ fun p : Fin n × Fin n => X p.1 p.2
  rw [show X = ∑ k ∈ s, c k • minpoly_eq_of_monic_irreducible K (X.map (φ k)) from Matrix.ext fun i j => (e (i, j)).trans (by simp [minpoly_eq_of_monic_irreducible, Matrix.sum_apply])]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, chain_matrix_conditions_iff_descends.2 fun x => ?_, rfl⟩)
  rw [← map_mul_algebra_map_matrix, ← map_mul_rational]
  have := chain_matrix_conditions_iff_descends.1 h (exists_homogeneous_polynomial_over_algebra K x)
  rw [ad_base_change_1] at this
  exact congrArg (·.map (φ k)) this
theorem mem_of_galois_generators {S : Submodule K (transform_compatible n K)} (k : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients L ℚ, minpoly_eq_of_monic_irreducible K ω ∈ S) (h : X ∈ eval_two_relation_of_algebraic_coefficients L K) : X ∈ S :=
  (Submodule.span_le.2 (Set.image_subset_iff.2 k)) (mem_span_complexified_matrices_1 h)
theorem commute_of_chain_matrix (k : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients L ℚ, g * minpoly_eq_of_monic_irreducible K ω = minpoly_eq_of_monic_irreducible K ω * g) (h : X ∈ eval_two_relation_of_algebraic_coefficients L K) : g * X = X * g :=
  mem_of_galois_generators (S := LinearMap.eqLocus (LinearMap.mulLeft K g) (LinearMap.mulRight K g)) k h
theorem invariant_subspace_mul_vec (k : ∀ ω ∈ eval_two_relation_of_algebraic_coefficients L ℚ, ∀ v ∈ V, minpoly_eq_of_monic_irreducible K ω *ᵥ v ∈ V) (h : X ∈ eval_two_relation_of_algebraic_coefficients L K) : ∀ v ∈ V, X *ᵥ v ∈ V :=
  show X ∈ E.ContinuousPrimeFamilies.ThetaOrbitSeparation (V : Set _) V from mem_of_galois_generators k h
theorem mem_span_base_change {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n K} (h : ∀ t ∈ U, ad D.L K (exists_homogeneous_polynomial_over_algebra K t) *ᵥ y = 0) :
    y ∈ Submodule.span K (exists_homogeneous_polynomial_over_algebra K '' (D.exists_common_valuation_denominator U : Set _)) := mem_rat_span_iff_forall_linear.2 fun φ => mem_matrix_centralizer_iff.2 fun t u => by
  rw [← map_sum_mul_of_mem_subfield]
  have := h t u
  rw [ad_base_change_1] at this
  exact (congrArg (φ ∘ ·) this).trans (funext fun _ => φ.map_zero)
variable {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
include blo_104
theorem proj_comp_smul_add (h : exists_spanning_field_generators L N = ⊤) : ∃ ε ∈ eval_two_relation_of_algebraic_coefficients L K, ε * ε = ε ∧ LinearMap.range ε.mulVecLin = N := by
  letI := LT.mul_mem_both L K; letI := LT.la L K
  haveI := LT.integral_system_member_spec L K blo_104
  let N' : LieIdeal K (complex_coordinate_condition n K) := ⟨N, fun {x b} u => normalizer_eq_top_iff_1.1 h x b u⟩
  obtain ⟨M, c⟩ := exists_isCompl N'
  have c' : IsCompl N M.toSubmodule := LieSubmodule.isCompl_toSubmodule.2 c
  let f := N.subtype ∘ₗ N.linearProjOfIsCompl _ c'
  have f1 : ∀ x ∈ N, f x = x := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left c' ⟨x, u⟩)
  have f2 : ∀ x ∈ M, f x = 0 := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right c' ⟨x, u⟩)
  have map_ring_bifiltration_exp_mul_exp : ∀ x, f x ∈ N := fun x => Subtype.prop _
  have e : ∀ z, LinearMap.toMatrix' f *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' f, chain_matrix_conditions_iff_descends.2 fun x => ext_iff_mulVec.2 fun z => ?_, ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, e, e, f1 _ (map_ring_bifiltration_exp_mul_exp z)], le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ map_ring_bifiltration_exp_mul_exp z) fun z w => ⟨z, (e z).trans (f1 z w)⟩⟩
  obtain ⟨u, hu, v, wed_100, rfl⟩ := Submodule.mem_sup.1 (c'.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, mulVec_add, map_add, map_add, f1 u hu, f2 v wed_100, f1 _ (normalizer_eq_top_iff_1.1 h x u hu),
    f2 (ad L K x *ᵥ v) (M.lie_mem (x := x) wed_100), add_zero, add_zero]
theorem exists_scalar_mul_of_range_invariant [IsAlgClosed K] (c : ε ∈ eval_two_relation_of_algebraic_coefficients L K) (i : ε * ε = ε) (h : is_lie_invariant L (LinearMap.range ε.mulVecLin)) (u : X ∈ eval_two_relation_of_algebraic_coefficients L K) :
    ∃ z : K, ε * X = z • ε := by
  have k : ∀ v ∈ LinearMap.range ε.mulVecLin, X.mulVecLin v ∈ LinearMap.range ε.mulVecLin := fun v w => (mem_idempotent_range_iff_fixed i).2 (by
    rw [mulVecLin_apply, mulVec_mulVec, mul_comm_of_special_dimension blo_104 c u, ← mulVec_mulVec, (mem_idempotent_range_iff_fixed i).1 w])
  haveI := Submodule.nontrivial_iff_ne_bot.2 h.1.1
  obtain ⟨z, e⟩ := End.exists_eigenvalue (X.mulVecLin.restrict k)
  obtain ⟨v, e1, e2⟩ := e.exists_hasEigenvector
  have spe_100 : X *ᵥ v.1 = z • v.1 := congrArg Subtype.val (End.mem_eigenspace_iff.1 e1)
  have := coordinate_polynomial_base_change (V := LinearMap.range ε.mulVecLin ⊓ End.eigenspace X.mulVecLin z) c i h
    ((Submodule.ne_bot_iff _).2 ⟨v.1, ⟨v.2, End.mem_eigenspace_iff.2 spe_100⟩, fun z => e2 (Subtype.ext z)⟩) inf_le_left fun x =>
      lie_compatible_iff_le_normalizer.2 fun b w => ⟨normalizer_eq_top_iff_1.1 h.1.2 _ b w.1, End.mem_eigenspace_iff.2 (by
        rw [mulVecLin_apply, ad_mul_vec_coordinates u, show X *ᵥ b = z • b from End.mem_eigenspace_iff.1 w.2, mulVec_smul])⟩
  refine ⟨z, ext_iff_mulVec.2 fun y => ?_⟩
  rw [mul_comm_of_special_dimension blo_104 c u, ← mulVec_mulVec, smul_mulVec]
  exact End.mem_eigenspace_iff.1 (this.ge ⟨y, rfl⟩).2
theorem eq_top_of_invariant_projectors (h : ∀ ε ∈ eval_two_relation_of_algebraic_coefficients L K, ε * ε = ε → is_lie_invariant L (LinearMap.range ε.mulVecLin) → ∀ x, ε *ᵥ x ∈ V) : V = ⊤ := by
  let N : polynomial_base n K := sSup {W | exists_spanning_field_generators L W = ⊤ ∧ W ≤ V}
  have n1 : exists_spanning_field_generators L N = ⊤ := normalizer_eq_top_iff_1.2 fun x => (sSup_le (a := N.comap (ad L K x).mulVecLin) fun W w b u =>
    (le_sSup w : W ≤ N) (normalizer_eq_top_iff_1.1 w.1 x b u))
  obtain ⟨ε, c, i, r⟩ := proj_comp_smul_add blo_104 n1
  by_cases z : LinearMap.ker ε.mulVecLin = ⊥
  · exact top_le_iff.1 ((r.symm.trans (LinearMap.ker_eq_bot_iff_range_eq_top.1 z)).ge.trans (sSup_le fun _ w => w.2))
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : polynomial_base n K => V ≠ ⊥ ∧ exists_spanning_field_generators L V = ⊤) _ ⟨z, normalizer_eq_top_iff_1.2 fun x b
    (u : ε *ᵥ b = 0) => show ε *ᵥ _ = 0 by rw [ad_mul_vec_coordinates c, u, mulVec_zero]⟩
  obtain ⟨ε', c', i', r'⟩ := proj_comp_smul_add blo_104 m.1.2
  have : M ≤ N := le_sSup ⟨m.1.2, r' ▸ fun _ ⟨x, e⟩ => e ▸ h ε' c' i' (r' ▸ m) x⟩
  exact absurd (eq_bot_iff.2 fun x u => ((mem_idempotent_range_iff_fixed i).1 (r.ge (this u))).symm.trans (l u)) m.1.1
omit blo_104
open Polynomial in
theorem semisimple_ad_substitution {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} (p : x ∈ homogeneous_system_of_integral_extension D.L) {t : complex_coordinate_condition D.n ℚ} (h : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field t = 0) :
    End.IsSemisimple (toLinAlgEquiv' (ad D.L K (exists_homogeneous_polynomial_over_algebra K t))) := by
  have z : minpoly ℚ (ad D.L ℚ t) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨P, s, k, d⟩ : ∃ P : ℚ[X], Squarefree P ∧ ∃ k, minpoly ℚ (ad D.L ℚ t) ∣ P ^ k := by
    obtain ⟨P, k, s, -, d⟩ := exists_squarefree_dvd_pow_of_ne_zero z
    exact ⟨P, s, k, d⟩
  have c : ad D.L ℝ x * ad D.L ℝ (cartier_operator_of_perfect_field t) = ad D.L ℝ (cartier_operator_of_perfect_field t) * ad D.L ℝ x := sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, h, ad_zero_2])
  have e : aeval (ad D.L ℚ t) P = 0 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) (fib_100.ProjectivePolynomials.ad_kernel_stable p.2 (A := ad D.L ℝ (cartier_operator_of_perfect_field t)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, mul_assoc, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, (Commute.pow_left c 2).eq]) fun μ v u => by
    have u' : (ad D.L ℚ t).map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v := by rw [← u, ad_rat_cast_2]; rfl
    have e1 := fib_100.ProjectivePolynomials.ev u' (P ^ k)
    rw [(minpoly.dvd_iff.1 d :), Matrix.map_zero _ Rat.cast_zero, zero_mulVec, map_pow] at e1
    simp only [Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
    rw [fib_100.ProjectivePolynomials.ev u' P]
    exact smul_eq_zero.2 ((smul_eq_zero.1 e1.symm).imp_left eq_zero_of_pow_eq_zero))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := P.map (algebraMap ℚ K))
    (PerfectField.separable_iff_squarefree.2 s).map.squarefree ?_
  rw [aeval_algHom_apply, aeval_map_algebraMap, ad_base_change_1]
  have := aeval_algHom_apply (Algebra.ofId ℚ K).mapMatrix (ad D.L ℚ t) P
  rw [e, map_zero] at this
  exact (congrArg _ this).trans (map_zero _)
theorem semisimple_of_mem_commuting_span {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {S : Set (End K E)} (s : ∀ f ∈ S, f.IsSemisimple)
    (c : ∀ f ∈ S, ∀ g ∈ S, Commute f g) {f : End K E} (m : f ∈ Submodule.span K S) : f.IsSemisimple := by
  have c1 : ∀ f ∈ Submodule.span K S, ∀ g ∈ Submodule.span K S, Commute f g := fun f u g v =>
    Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight K g) (LinearMap.mulLeft K g)) |>.2 (fun f u =>
      Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft K f) (LinearMap.mulRight K f)) |>.2 (c f u) v) u
  induction m using Submodule.span_induction with
  | mem f m => exact s f m
  | zero => exact End.isSemisimple_zero
  | add a b u v p q => exact p.add_of_commute (c1 a u b v) q
  | smul t a _ p => exact End.IsSemisimple_smul t p
theorem semisimple_ad_of_mem_span {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} (p : D.SmallRangeSequence 𝔱 x) (c : D.exists_common_valuation_denominator 𝔱 = 𝔱) {W : transform_compatible D.n K} (w : Lie.ProductFieldAutomorphism D.L W)
    {a : complex_coordinate_condition D.n K} (m : W⁻¹ *ᵥ a ∈ Submodule.span K (exists_homogeneous_polynomial_over_algebra K '' (𝔱 : Set _))) : (minpoly K (ad D.L K a)).Separable := by
  have i := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 w.1)
  have s : End.IsSemisimple (toLinAlgEquiv' (ad D.L K (W⁻¹ *ᵥ a))) := by
    generalize W⁻¹ *ᵥ a = b at m
    have := Submodule.apply_mem_span_image_of_mem_span ((toLinAlgEquiv' : transform_compatible D.n K ≃ₐ[K] _).toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L K) m
    refine semisimple_of_mem_commuting_span ?_ ?_ this
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
      exact semisimple_ad_substitution (connectedComponentIn_subset _ _ p.1) (mem_centralizer_iff_ad_mul_vec_eq_zero.1 (c.symm ▸ rational_cast_mem_real_span u : cartier_operator_of_perfect_field t ∈ derivation_residue_set (D.exists_common_valuation_denominator 𝔱)) x p.2.2)
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩ _ ⟨_, ⟨t', u', rfl⟩, rfl⟩
      have : Commute (ad D.L K (exists_homogeneous_polynomial_over_algebra K t)) (ad D.L K (exists_homogeneous_polynomial_over_algebra K t')) := sub_eq_zero.1 (by
        rw [← ad_mul_vec_eq_commutator, ad_base_change_1, rat_matrix_mul_vec_scalar_extension, mem_matrix_centralizer_iff.1 (c.ge u') t u, ad_base_change_1, ad_zero_2, matrix_lift_zero])
      exact this.map (toLinAlgEquiv' : transform_compatible D.n K ≃ₐ[K] _)
  have e := s.minpoly_squarefree
  rw [minpoly.algEquiv_eq] at e
  refine (PerfectField.separable_iff_squarefree.2 e).of_dvd (minpoly.dvd _ _ ?_)
  have : ad D.L K a = MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct w.1.unit) (ad D.L K (W⁻¹ *ᵥ a)) := by
    rw [MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv, IsUnit.unit_spec,
      ← SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq w.2 i, mulVec_mulVec, i, one_mulVec]
  rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end finite_scale_index.E7
