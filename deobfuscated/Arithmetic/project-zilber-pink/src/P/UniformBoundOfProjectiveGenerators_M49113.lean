import P.MeasureEstimateOfContinuousGraph_M07789
import P.IsTranscendenceBasisSumElim_M75207

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.W
open Matrix Module finite_scale_index.L
open Lie (Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : IntegralLieBracket n} {K F ι : Type} [Field K] [Field F] [Fintype ι] {O : ValuationSubring K}
  {φ : O →+* F} {hs : Function.Surjective φ}

theorem aeval_int_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a : R) (p : Polynomial ℤ) :
    Polynomial.aeval (f a) p = f (Polynomial.aeval a p) := Polynomial.aeval_algHom_apply f.toIntAlgHom a p

theorem exists_idempotent_of_prime_components {e : Fin n → transform_compatible n K} (he : CompleteOrthogonalIdempotents e) (i : ∀ χ, complex_matrix_condition_9 O (e χ)) {A : transform_compatible n K}
    (a : A ∈ Submodule.span K (Set.range e)) : (∀ c, IntegralMatrixRealization c A → complex_matrix_condition_9 O A) ∧
      (∀ B ∈ Submodule.span K (Set.range e), A * B = B * A) ∧ ∃ B, B * A * A = A := by
  let ψ := AlgHom.ofLinearMap (Fintype.linearCombination K e) (by simp [Fintype.linearCombination_apply, he.complete])
    fun a b => by simp [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, he.mul_eq, smul_smul, mul_comm]
  rw [← Fintype.range_linearCombination] at a ⊢
  obtain ⟨a, rfl : ψ a = A⟩ := a
  refine ⟨fun c z => show ∑ χ, a χ • e χ ∈ O.toSubring.matrix from sum_mem fun χ _ j k => ?_, ?_, ψ a⁻¹, ?_⟩
  · have := map_mul ψ (Polynomial.aeval a (residue_factors_through_zmod c)) (Pi.single χ 1)
    rw [show ψ (Polynomial.aeval a (residue_factors_through_zmod c)) = 0 from (Polynomial.aeval_algHom_apply (ψ.restrictScalars ℤ) a _).symm.trans z,
      zero_mul, ← Pi.single_mul_right, mul_one] at this
    refine (smul_eq_zero.1 ((Fintype.linearCombination_apply_single K e _ _).symm.trans this)).elim
      (fun z => O.mul_mem (a χ) _ ?_ (i χ j k)) fun z => by simp [z]
    simp only [map_prod, map_sub, Polynomial.aeval_X, eq_intCast, map_intCast, Finset.prod_apply,
      Finset.prod_eq_zero_iff] at z
    exact z.elim fun l p => (sub_eq_zero.1 p.2).symm ▸ intCast_mem O l
  · rintro _ ⟨b, rfl⟩
    exact (map_mul ψ a b).symm.trans ((congrArg ψ (mul_comm a b)).trans (map_mul ψ b a))
  · rw [← map_mul, ← map_mul]
    exact congrArg ψ (funext fun χ => inv_mul_mul_self (a χ))

theorem homogeneous_piece_bound_of_fg (d : complex_coordinate_condition n K →ₗ[K] ι → K) (V : WeightedIrreducibilityBounds n K) (h : ∀ m ∈ V, (∀ i, d m i ∈ O) → ∃ a : complex_coordinate_condition n O, O.subtype ∘ a ∈ V ∧
    ∀ i, O.valuation (d (m - O.subtype ∘ a) i) < 1) :
    ∃ e : ι → complex_coordinate_condition n O, (∀ q, O.subtype ∘ e q ∈ V) ∧ ∀ m ∈ V, d m = d (∑ q, d m q • O.subtype ∘ e q) := by
  obtain ⟨σ, s1, s2⟩ := exists_nsmul_mem_lattice_span O LinearMap.id (fun _ h => h) (V.map d)
  let j := (Algebra.linearMap O K).compLeft (Fin n)
  choose e e1 e2 using fun q => Submodule.le_of_le_smul_of_le_jacobson_bot (N := ((V.restrictScalars O).comap j).map
    (d.restrictScalars O ∘ₗ j)) (Submodule.fg_span (Set.finite_range σ)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => by
      obtain ⟨⟨m, p, r⟩, i⟩ := s1 q
      obtain ⟨a, a1, a2⟩ := h m p (r ▸ i)
      rw [← r, ← add_sub_cancel (O.subtype ∘ a) m, map_add, s2 (d (m - _)) ⟨_, sub_mem p a1, rfl⟩]
      exact Submodule.add_mem_sup ⟨a, a1, rfl⟩ (sum_mem fun p _ => Submodule.smul_mem_smul (r := (⟨_,
        (O.valuation_le_one_iff _).1 (a2 p).le⟩ : O)) ((O.valuation_lt_one_iff _).2 (a2 p)) (Submodule.subset_span ⟨p, rfl⟩))))
    (Submodule.subset_span ⟨q, rfl⟩)
  refine ⟨e, e1, fun m p => (s2 _ ⟨m, p, rfl⟩).trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul, ← e2]; rfl

theorem exists_preimage_of_integral (W : Submodule F (ι → F)) : ∃ V, dist_le_of_rare_residue_error φ hs V = W := by
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq F (W : Set (ι → F))
  choose b hb using fun j => hs.comp_left (f j)
  refine ⟨Submodule.span K (Set.range fun j => O.subtype ∘ b j), le_antisymm ?_ ((f2.trans W.span_eq).ge.trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨b j, Submodule.subset_span ⟨j, rfl⟩, hb j⟩)))⟩
  rintro _ ⟨a, m, rfl⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 m
  obtain rfl | z := eq_or_ne c 0
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg φ (Subtype.ext (by simpa using (congrFun e i).symm))).trans
      (map_zero φ))).mpr (zero_mem W)
  obtain ⟨j, p, q⟩ := exists_primitive_residue_multiple (O := O) z
  have r : ∀ i, ((∑ k, ⟨_, q k⟩ * b k i : O) : K) = (c j)⁻¹ * a i := fun i => by
    simp [show (a i : K) = _ from (congrFun e i).symm, Finset.mul_sum, mul_assoc]
  have s : ∀ i, φ (∑ k, ⟨_, q k⟩ * b k i) = (∑ k, φ ⟨_, q k⟩ • f k) i := fun i => by simp [← hb]
  have w := sum_mem (t := .univ) fun k _ => W.smul_mem (φ ⟨_, q k⟩) (f1 k)
  obtain t | t := O.mem_or_inv_mem (c j)
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg _ (s i).symm).trans ((map_mul φ _ _).symm.trans (congrArg φ
      (Subtype.ext ((congrArg _ (r i)).trans (mul_inv_cancel_left₀ p _))))))).mp (W.smul_mem (φ ⟨_, t⟩) w)
  have u : ∑ k, φ ⟨_, q k⟩ • f k = φ ⟨_, t⟩ • φ ∘ a := funext fun i => (s i).symm.trans ((congrArg φ
    (Subtype.ext (r i))).trans (map_mul φ ⟨_, t⟩ _))
  refine (W.smul_mem_iff fun z => one_ne_zero ((map_one φ).symm.trans (.trans (congrArg φ (Subtype.ext
    (inv_mul_cancel₀ p).symm)) (Fintype.linearIndependent_iff.1 map_ring_bifiltration_exp_mul_exp _ (u.trans (smul_eq_zero_of_left z _)) j)))).1 (u ▸ w)

variable (O) in
omit [Fintype ι] in
def RelativelyClosedPullbackField (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < 1
variable [DecidableEq ι]
variable (O) in
def WeightReflectionOrbit {G : Type} [Group G] (v : G → Matrix ι ι K) (B : Set (Matrix ι ι K)) : Prop := ∀ W : Submodule K (ι → K), ∃ E,
  complex_matrix_condition_9 O E ∧ (∀ w, E *ᵥ w ∈ W) ∧ (∀ w ∈ W, E *ᵥ w = w) ∧ ∀ s : ι → G, (∀ γ, ∃ i, RelativelyClosedPullbackField O ((1 - E) * v ((s i)⁻¹ * γ) * E) ∧
    RelativelyClosedPullbackField O ((1 - E) * v (γ⁻¹ * s i) * E)) → ∀ x ∈ B, complex_matrix_condition_9 O x → RelativelyClosedPullbackField O ((1 - E) * x * E)
theorem exists_matrix_lift_1 {A : Matrix ι ι K} (h : complex_matrix_condition_9 O A) : ∃ a, O.subtype.mapMatrix a = A := ⟨of fun i j => ⟨_, h i j⟩, rfl⟩

theorem theta_bound_of_reduced_periods {G : Type} [Group G] (m : G →* Matrix ι ι O) {B : LieSubalgebra K (Matrix ι ι K)}
    (o : WeightReflectionOrbit O (fun γ => O.subtype.mapMatrix (m γ)) B) (W : Submodule F (ι → F))
    (c : (Set.range fun γ => W.map (φ.mapMatrix (m γ)).mulVecLin).encard ≤ Fintype.card ι) :
    ∀ x ∈ restrict_lie_subalgebra φ hs B, W.map x.mulVecLin ≤ W := by
  rintro _ ⟨x, p, rfl⟩
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact fun w _ => Subsingleton.elim 0 w ▸ zero_mem W
  obtain ⟨V, rfl⟩ := exists_preimage_of_integral (hs := hs) W
  obtain ⟨E, e0, e1, e2, o⟩ := o V
  obtain ⟨E, rfl⟩ := exists_matrix_lift_1 e0
  have r1 : ∀ w, φ.mapMatrix E *ᵥ w ∈ dist_le_of_rare_residue_error φ hs V := hs.comp_left.forall.2 fun w =>
    ⟨E *ᵥ w, map_matrix_mul_vec_1 O.subtype E w ▸ e1 _, map_matrix_mul_vec_1 φ E w⟩
  have r2 : ∀ w ∈ dist_le_of_rare_residue_error φ hs V, φ.mapMatrix E *ᵥ w = w := by
    rintro _ ⟨w, q, rfl⟩
    exact (map_matrix_mul_vec_1 φ E w).symm.trans (congrArg _ (Subtype.val_injective.comp_left ((map_matrix_mul_vec_1 O.subtype E w).trans (e2 _ q))))
  have st : ∀ A, RelativelyClosedPullbackField O ((1 - O.subtype.mapMatrix E) * O.subtype.mapMatrix A * O.subtype.mapMatrix E) ↔
      (dist_le_of_rare_residue_error φ hs V).map (φ.mapMatrix A).mulVecLin ≤ dist_le_of_rare_residue_error φ hs V := fun A => by
    rw [← map_one O.subtype.mapMatrix, ← map_sub, ← map_mul, ← map_mul]
    refine ((forall₂_congr fun i j => (map_eq_zero_iff_valuation_lt_one φ hs).symm).trans (Matrix.ext_iff (M := φ.mapMatrix _) (N := 0))).trans ?_
    simp only [map_mul, map_sub, map_one, ext_iff_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, sub_eq_zero]
    exact ⟨fun h _ ⟨w, q, e⟩ => e ▸ r2 w q ▸ (congrArg (· ∈ _) (h w)).mpr (r1 _), fun h w => (r2 _ (h ⟨_, r1 w, rfl⟩)).symm⟩
  obtain ⟨f, -, i⟩ := (Set.finite_of_encard_le_coe c).exists_injOn_of_encard_le (t := (Set.univ : Set ι)) (by simpa using c)
  have k : ∀ a b : G, (dist_le_of_rare_residue_error φ hs V).map (φ.mapMatrix (m a)).mulVecLin = (dist_le_of_rare_residue_error φ hs V).map (φ.mapMatrix (m b)).mulVecLin →
      (dist_le_of_rare_residue_error φ hs V).map (φ.mapMatrix (m (a⁻¹ * b))).mulVecLin ≤ dist_le_of_rare_residue_error φ hs V := fun a b e => by
    rw [map_mul, map_mul, mulVecLin_mul, Submodule.map_comp, ← e, ← Submodule.map_comp, ← mulVecLin_mul, ← map_mul,
      ← map_mul, inv_mul_cancel, map_one, map_one, mulVecLin_one, Submodule.map_id]
  refine (st x).1 (o (Function.invFun fun γ => f ((dist_le_of_rare_residue_error φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) (fun γ => ?_) _ p
    fun i j => (x i j).2)
  have := i ⟨_, rfl⟩ ⟨γ, rfl⟩ (Function.invFun_eq (f := fun γ => f ((dist_le_of_rare_residue_error φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) ⟨γ, rfl⟩)
  exact ⟨_, (st _).2 (k _ _ this), (st _).2 (k _ _ this.symm)⟩

variable [CharZero K]
def res_100 (τ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K) {V : WeightedIrreducibilityBounds n K} (s : Sub L V)
    (h : ∀ x ∈ V, ∀ y ∈ V, τ (ad L K x *ᵥ y) = τ x * τ y - τ y * τ x) : exists_subst_hom_preserving_constant s →ₗ⁅K⁆ Matrix ι ι K :=
  ⟨τ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem level_lattice_pair_of_killing_1 {τ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K} {V : WeightedIrreducibilityBounds n K} {s : Sub L V} {h} (i : ∀ x ∈ V, τ x = 0 → x = 0)
    (k : LieAlgebra.IsKilling K (res_100 τ s h).range) : level_lattice_pair L V := level_lattice_pair_of_killing s ((res_100 τ s h).equivRangeOfInjective
  ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (i _ x.2 z))).symm.isKilling
omit [CharZero K] in
theorem level_lattice_pair_sup {A B : WeightedIrreducibilityBounds n K} (a : level_lattice_pair L A) (b : level_lattice_pair L B) (c : ∀ x ∈ A, ∀ y ∈ B, ad L K x *ᵥ y = 0) : level_lattice_pair L (A ⊔ B) := by
  have k : ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, ad L K (x + y) *ᵥ (x' + y') = ad L K x *ᵥ x' + ad L K y *ᵥ y' :=
    fun x p y q x' p' y' q' => by simp [ad_add_3, add_mulVec, mulVec_add, c x p y' q', ad_mul_vec_eq_neg_swap y x', c x' p' y q]
  refine ⟨fun _ m _ l => ?_, fun _ m h => ?_⟩ <;> obtain ⟨x, p, x', p', rfl⟩ := Submodule.mem_sup.1 m
  · obtain ⟨y, q, y', q', rfl⟩ := Submodule.mem_sup.1 l
    exact (congrArg (· ∈ _) (k x p x' p' y q y' q')).mpr (Submodule.add_mem_sup (a.1 x p y q) (b.1 x' p' y' q'))
  have h := fun y q y' q' => ((congrArg _ (k x p x' p' y q y' q')).trans (k x p x' p' _ (a.1 x p y q) _
    (b.1 x' p' y' q'))).symm.trans (h _ (Submodule.add_mem_sup q q'))
  rw [a.2 x p fun y q => by simpa [Lie.exists_integral_commutator_expansion] using h y q 0 (zero_mem B), b.2 x' p' fun y q => by
    simpa [Lie.exists_integral_commutator_expansion] using h 0 (zero_mem A) y q, add_zero]

variable [CharZero F] [IsAlgClosed K]
theorem is_killing_of_trace_condition {τ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K} {V : WeightedIrreducibilityBounds n K} (s : level_lattice_pair L V) (h) {t : K} (ht : t ∉ O)
    (u : ∀ x ∈ V, (∀ a ∈ V, complex_matrix_condition_9 O (τ a) → (τ x * τ a).trace ∈ O) → complex_matrix_condition_9 O (τ x)) :
    LieAlgebra.IsKilling F (restrict_lie_subalgebra φ hs (res_100 τ s.1 h).range) :=
  lie_subalgebra_valuation_criterion ht _ (fun Q q _ ⟨x, e⟩ => e ▸ s.eq_zero_of_orthogonal_brackets (Q := Q.comap τ) (fun a p b r => (congrArg (· ∈ Q) (h a p b r)).mpr
    (q _ ⟨⟨a, p⟩, rfl⟩ _ ⟨⟨b, r⟩, rfl⟩)) x.2) (by rintro _ ⟨x, rfl⟩ a; exact u _ x.2 fun y p => a _ ⟨⟨y, p⟩, rfl⟩)

include hs in
theorem uniform_bound_of_projective_generators (bifiltration_and_deriv_compatibility_of_over : lie_algebra_eq_and_is_killing) {J} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (hQ : ∀ q : ℚ, (q : K) ∈ O) {t : K} (ht : t ∉ O) {c₀ : ℕ} {U : WeightedIrreducibilityBounds n K}
    (d : Loc L ι c₀ O 1 U) (o : WeightReflectionOrbit O (fun γ : d.Γ => γ.1.2.1) (d.ρ '' U)) : EquivariantThetaMap L O 1 U := by
  obtain ⟨Z, 𝔢, 𝔰, e, ρ, Γ, ⟨⟨exists_kernel_vector_detecting_rows, h_loc_11046, integer_component_hom, le⟩, ⟨nat_matrix_cast, block_matrix_complexity_bound⟩, it, fx⟩, ⟨he, contract_wedge, 𝔱, tendsto_coeff_sum_smul, residue_approximation_of_discrete_norm, cartan_sum_bracket_generators⟩, ⟨_, successor_subspace⟩, ⟨inj, rep⟩, grp⟩ := d
  dsimp only at o
  replace exists_kernel_vector_detecting_rows := level_lattice_pair_of_spectral_condition exists_kernel_vector_detecting_rows
  replace h_loc_11046 := level_lattice_pair_of_spectral_condition h_loc_11046
  replace integer_component_hom := level_lattice_pair_of_spectral_condition integer_component_hom
  simp only [EquivariantThetaMap, one_smul] at contract_wedge rep successor_subspace ⊢
  have := ofl_100 φ hs
  have weighted_polynomial_degree : Function.Injective (O.subtype.mapMatrix (m := ι)) := map_injective Subtype.val_injective
  have affine_lie_morphism_of_torsion_fixed : ∀ {x : complex_coordinate_condition n K}, GeneratedFunctionAlgebra O x → ∃ a, O.subtype ∘ a = x := fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩
  have a1 : ∀ {x : complex_coordinate_condition n K}, GeneratedFunctionAlgebra O x → complex_matrix_condition_9 O (ad L K x) := fun h => (affine_lie_morphism_of_torsion_fixed h).elim fun a e i j =>
    e ▸ map_matrix_ad O.subtype a ▸ (ad L O a i j).2
  have tr : ∀ {A B : transform_compatible n K}, complex_matrix_condition_9 O A → complex_matrix_condition_9 O B → (A * B).trace ∈ O := fun a b =>
    sum_mem fun i _ => mul_mem (S := Subring _) (s := O.toSubring.matrix) a b i i
  have a2 : ∀ {x : complex_coordinate_condition n K}, complex_matrix_condition_9 O (ad L K x) → GeneratedFunctionAlgebra O x := fun {x} h => one_smul K x ▸ equivariant_theta_map_of_nondegenerate (V := ⊤) (φ := φ) (hs := hs)
    (fun y _ a => eq_zero_of_top_le_eval blo_104 fun z _ => (scaled_pairing_comm z y).trans (a z ((hs.comp_left z).imp fun _ e => ⟨trivial, e⟩))) x trivial
    fun a _ p => dot_killing_mul_vec_eq_trace_2 (L := L) x a ▸ tr h (a1 p)
  have a3 : ∀ s ∈ 𝔱 ⊔ Z, ∀ c, IntegralMatrixRealization c (ad L K s) → GeneratedFunctionAlgebra O s := fun s m c z => a2 ((exists_idempotent_of_prime_components he contract_wedge (cartan_sum_bracket_generators s m)).1 c z)
  have or : ∀ u ∈ U, ∀ a ∈ 𝔢, u ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ a = 0 := fun u p a q => (scaled_pairing_comm u a).trans (exists_kernel_vector_detecting_rows.eq_zero_of_orthogonal_brackets (Q := valuation_bound_polynomial_eval L u)
    (fun a p' b _ => (ad_skew_adjoint a b u).trans (by rw [show ad L K a *ᵥ u = 0 from block_matrix_complexity_bound a p' u p]; simp)) q :)
  obtain ⟨π, p1, p2⟩ : ∃ π : End K (complex_coordinate_condition n K), (∀ a ∈ 𝔢, π a = 0) ∧ ∀ u ∈ U, π u = u := by
    obtain ⟨C, l, c⟩ := (Submodule.disjoint_def.2 fun x p q => h_loc_11046.2 x q fun y r => block_matrix_complexity_bound x p _ (h_loc_11046.1 x q y r)).exists_isCompl
    exact ⟨.ofIsCompl c 0 U.subtype, fun a p => LinearMap.ofIsCompl_apply_left c ⟨a, l p⟩,
      fun a p => LinearMap.ofIsCompl_apply_right c ⟨a, p⟩⟩
  have projection_eq_of_bracket_eq_zero : ∀ s ∈ 𝔢 ⊔ U, π s ∈ U ∧ s - π s ∈ 𝔢 ∧ (GeneratedFunctionAlgebra O s → GeneratedFunctionAlgebra O (π s)) ∧
      ∀ s' ∈ 𝔢 ⊔ U, π (ad L K s *ᵥ s') = ad L K (π s) *ᵥ π s' := fun s m => by
    obtain ⟨a, p, u, q, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, p1 a p, p2 u q, zero_add, add_sub_cancel_right]
    refine ⟨q, p, fun h i => (add_mem_cancel_left (successor_subspace a p (fun b r w => ?_) i)).1 (h i), fun s m => ?_⟩
    · have := dot_killing_mul_vec_eq_trace_2 (L := L) _ b ▸ tr (a1 h) (a1 w)
      rwa [add_dotProduct, or u q b r, add_zero] at this
    obtain ⟨b, r, v, w, rfl⟩ := Submodule.mem_sup.1 m
    simp [ad_add_3, add_mulVec, mulVec_add, ad_mul_vec_eq_neg_swap u b, show ad L K b *ᵥ u = 0 from block_matrix_complexity_bound b r u q, p1 b r, p2 v w,
      show ad L K a *ᵥ v = 0 from block_matrix_complexity_bound a p v w, show π (ad L K a *ᵥ b) = 0 from p1 _ (exists_kernel_vector_detecting_rows.1 a p b r),
      show π (ad L K u *ᵥ v) = ad L K u *ᵥ v from p2 _ (h_loc_11046.1 u q v w)]
  have hU : 𝔰.map π ≤ U := fun _ ⟨s, m, e⟩ => e ▸ (projection_eq_of_bracket_eq_zero s (le m)).1
  have sh : Sub L (𝔰.map π) := by
    rintro _ ⟨s, m, rfl⟩ _ ⟨s', m', rfl⟩
    exact ⟨_, integer_component_hom.1 s m s' m', (projection_eq_of_bracket_eq_zero s (le m)).2.2.2 s' (le m')⟩
  have weierstrass_polynomial : ∀ γ ∈ Γ, ∀ x ∈ 𝔰.map π, γ.1.1 *ᵥ x ∈ 𝔰.map π := fun γ a x m => by
    obtain ⟨g1, g2, -⟩ := (grp γ a).2.2 x (hU m)
    obtain ⟨s, m, rfl⟩ := m
    obtain ⟨s, m, b, q, r⟩ := Submodule.mem_sup.1 (g2 (sub_sub_cancel s (π s) ▸ sub_mem (Submodule.mem_sup_left m)
      (Submodule.mem_sup_right (projection_eq_of_bracket_eq_zero s (le m)).2.1)))
    exact ⟨s, m, by rw [← p2 _ g1, ← r, map_add, p1 b q, add_zero]⟩
  obtain ⟨τ, t1⟩ : ∃ τ : complex_coordinate_condition n F →ₗ[F] Matrix ι ι F, ∀ a t, O.subtype ∘ a ∈ U → O.subtype.mapMatrix t = ρ (O.subtype ∘ a) →
      φ.mapMatrix t = τ (φ ∘ a) := by
    obtain ⟨f, f1, f2⟩ := exists_nsmul_mem_lattice_span O LinearMap.id (fun _ h => h) U
    choose R hR using fun p => exists_matrix_lift_1 ((rep _ (f1 p).1).2.1 (f1 p).2)
    refine ⟨Fintype.linearCombination F fun p => φ.mapMatrix (R p), fun a t m q => ?_⟩
    rw [show t = ∑ p, a p • R p from weighted_polynomial_degree (by
      rw [q, f2 _ m, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, ← hR]; rfl), map_sum]
    exact Finset.sum_congr rfl fun p _ => Matrix.ext fun _ _ => map_mul φ _ _
  have t2 := fun (a : complex_coordinate_condition n O) (m : O.subtype ∘ a ∈ 𝔰.map π) => exists_matrix_lift_1 ((rep _ (hU m)).2.1 fun i => (a i).2)
  have matrix_submodule_bound_combined : ∀ x ∈ dist_le_of_rare_residue_error φ hs (𝔰.map π), ∀ y ∈ dist_le_of_rare_residue_error φ hs (𝔰.map π), τ (ad L F x *ᵥ y) = τ x * τ y - τ y * τ x := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    obtain ⟨s, u⟩ := t2 a p
    obtain ⟨t, v⟩ := t2 b q
    rw [← t1 a s (hU p) u, ← t1 b t (hU q) v, ← map_mul, ← map_mul, ← map_sub, ← map_commutator_expansion]
    exact (t1 _ _ (map_commutator_expansion O.subtype a b ▸ hU (sh _ p _ q)) (by
      rw [map_sub, map_mul, map_mul, u, v, map_commutator_expansion]; exact ((rep _ (hU p)).1 _ (hU q)).symm)).symm
  have := integer_component_hom.scaled_mul_mem_filtration
  have tt : ∀ x ∈ 𝔱, ∀ y ∈ 𝔱, ad L K x *ᵥ y = 0 := fun x p y q => eq_zero_of_ad_eq_zero blo_104 ((ad_mul_vec_eq_commutator x y).trans (sub_eq_zero.2
    ((exists_idempotent_of_prime_components he contract_wedge (cartan_sum_bracket_generators x (Submodule.mem_sup_left p))).2.1 _ (cartan_sum_bracket_generators y (Submodule.mem_sup_left q)))))
  let H : LieSubalgebra K (exists_subst_hom_preserving_constant integer_component_hom.1) := ⟨𝔱.comap 𝔰.subtype, fun p q => (congrArg (· ∈ 𝔱) (tt _ p _ q)).mpr (zero_mem _)⟩
  have := is_cartan_of_double_bracket (H := H) (fun x p y q => Subtype.ext (tt _ p _ q)) fun y a => residue_approximation_of_discrete_norm _ y.2 fun x p => (ad_mul_vec_eq_neg_swap _ x).trans
    (neg_eq_zero.2 ((exists_idempotent_of_prime_components he contract_wedge (cartan_sum_bracket_generators x (Submodule.mem_sup_left p))).2.2.elim fun B r => by
      rw [← r, ← mulVec_mulVec, ← mulVec_mulVec]
      exact (congrArg (B *ᵥ ·) (congrArg Subtype.val (a ⟨x, tendsto_coeff_sum_smul p⟩ p))).trans (mulVec_zero B)))
  obtain ⟨κ, _, ⟨b⟩⟩ := is_transcendence_basis_sum_elim H
  let σ := res_100 (ρ ∘ₗ π) integer_component_hom.1 fun x p y q => (congrArg ρ ((projection_eq_of_bracket_eq_zero x (le p)).2.2.2 y (le q))).trans
    ((rep _ (projection_eq_of_bracket_eq_zero x (le p)).1).1 _ (projection_eq_of_bracket_eq_zero y (le q)).1)
  have ih := fun i => (projection_eq_of_bracket_eq_zero _ (le (b.h i).2)).2.2.1 ((exists_integral_realization_image b (res_100 (matrix_to_derivation_polynomial L K) integer_component_hom.1 fun x _ y _ => ad_mul_vec_eq_commutator x y) i).elim
    (a3 _ (Submodule.mem_sup_left (b.h' i).2)))
  obtain ⟨evr_100, blm_100, def_100⟩ := centralizer_of_mapped_range b σ (φ := φ) (hs := hs) hQ fun i => (rep _ (projection_eq_of_bracket_eq_zero _ (le (b.h i).2)).1).2.1 (ih i)
  choose m hm using fun γ : Γ => exists_matrix_lift_1 (grp _ γ.2).2.1
  let m' : Γ →* Matrix ι ι O := ⟨⟨m, weighted_polynomial_degree ((hm 1).trans (map_one _).symm)⟩, fun a b => weighted_polynomial_degree (by rw [map_mul, hm, hm, hm]; rfl)⟩
  have exists_alg_equiv_of_fixed_values : ∀ (γ : Γ) t, ∀ x ∈ 𝔰.map π, O.subtype.mapMatrix t = ρ x →
      O.subtype.mapMatrix (m γ * t * m γ⁻¹) = ρ (γ.1.1.1 *ᵥ x) := fun γ t x p q => by
    rw [map_mul, map_mul, q, hm, hm, ((grp _ γ.2).2.2 x (hU p)).2.2]
    exact γ.1.2.mul_inv_cancel_right _
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := bifiltration_and_deriv_compatibility_of_over F ι (restrict_lie_subalgebra φ hs (H.map σ)) (res_100 τ (ad_mul_vec_mem_1 sh) matrix_submodule_bound_combined).range (restrict_lie_subalgebra φ hs σ.range) _
    (φ.mapMatrix.toMonoidHom.comp m').toHomUnits.range (is_killing_of_trace_condition (φ := φ) (hs := hs) h_loc_11046 (fun x p => (rep x p).1) ht
      fun x p => (rep x p).2.2)
    (fun x p => (Submodule.span_le (p := (res_100 τ (ad_mul_vec_mem_1 sh) matrix_submodule_bound_combined).range.toSubmodule)).2 (by
      rintro _ ⟨i, T, q, rfl⟩
      obtain ⟨a, r⟩ := affine_lie_morphism_of_torsion_fixed (ih i)
      exact ⟨⟨_, a, ⟨_, (b.h i).2, r.symm⟩, rfl⟩, (t1 a T (r ▸ (projection_eq_of_bracket_eq_zero _ (le (b.h i).2)).1) (r ▸ q)).symm⟩) (evr_100 x p))
    (by
      rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
      obtain ⟨t, q⟩ := t2 a p
      exact ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, t1 a t (hU p) q⟩)
    (fun _ ⟨t, ⟨s, p⟩, q⟩ => ⟨t, ⟨⟨_, (projection_eq_of_bracket_eq_zero _ (le s.2)).1⟩, p⟩, q⟩)
    (fun x p => Submodule.span_mono (by
      rintro _ ⟨i, T, q, rfl⟩
      exact ⟨⟨T, ⟨_, (b.h' i).2, q.symm⟩, rfl⟩, (exists_integral_realization_image b σ i).imp fun c z => (aeval_int_map (φ.mapMatrix (m := ι)) T (residue_factors_through_zmod c)).trans
        ((congrArg φ.mapMatrix (weighted_polynomial_degree ((aeval_int_map _ T _).symm.trans (by rw [q, map_zero]; exact z)))).trans (map_zero _))⟩) (evr_100 x p))
    (fun x p => ⟨by
      rintro ⟨t, ⟨y, q, r⟩, rfl⟩ _ ⟨t', ⟨y', q', r'⟩, rfl⟩
      rw [Ring.lie_def, ← map_mul, ← map_mul, show t' * t = t * t' from weighted_polynomial_degree (by
        rw [map_mul, map_mul, ← r, ← r']
        exact sub_eq_zero.1 ((σ.map_lie y' y).symm.trans ((congrArg σ (Subtype.ext (tt _ q' _ q))).trans (map_zero σ)))),
        sub_self], blm_100 x p⟩) def_100
    (by
      rintro _ ⟨γ, rfl⟩
      have k : ∀ t, φ.mapMatrix (m γ * t * m γ⁻¹) = _ := fun t => (map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _))
      constructor
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        obtain ⟨t, q⟩ := t2 a p
        obtain ⟨g, r⟩ := exists_matrix_lift_1 (grp _ γ.2).1
        have u : O.subtype ∘ (g *ᵥ a) = γ.1.1.1 *ᵥ (O.subtype ∘ a) := (map_matrix_mul_vec_1 _ g a).trans (congrArg (· *ᵥ _) r)
        exact ⟨⟨_, g *ᵥ a, u ▸ weierstrass_polynomial _ γ.2 _ p, rfl⟩, (t1 _ _ (u ▸ hU (weierstrass_polynomial _ γ.2 _ p)) (u ▸ exists_alg_equiv_of_fixed_values γ t _ p q)).symm.trans
          ((k t).trans (congrArg (_ * · * _) (t1 a t (hU p) q)))⟩
      · rintro _ ⟨t, ⟨s, q⟩, rfl⟩
        obtain ⟨s', p, r⟩ := weierstrass_polynomial _ γ.2 _ ⟨s.1, s.2, rfl⟩
        exact ⟨_, ⟨⟨s', p⟩, (congrArg ρ r).trans (exists_alg_equiv_of_fixed_values γ t _ ⟨s.1, s.2, rfl⟩ q.symm).symm⟩, k t⟩)
    fun W c => theta_bound_of_reduced_periods m' (B := (res_100 ρ h_loc_11046.1 fun x p => (rep x p).1).range) (fun V => (o V).imp fun E h => ⟨h.1, h.2.1, h.2.2.1, fun s a _ ⟨x, r⟩ => h.2.2.2 s
      (fun γ => (a γ).imp fun i p => by simp only [← hm]; exact p) _ ⟨x.1, x.2, r⟩⟩) W (le_trans (Set.encard_le_encard
        (by rintro _ ⟨γ, rfl⟩; exact ⟨_, ⟨γ, rfl⟩, rfl⟩)) c)
  obtain ⟨f, f1, f2⟩ := homogeneous_piece_bound_of_fg (O := O) (ι := ι × ι) ((LinearMap.pi fun p => entryLinearMap K K p.1 p.2) ∘ₗ ρ) (𝔰.map π)
    fun x p i => by
      obtain ⟨t, q⟩ := exists_matrix_lift_1 (A := ρ x) fun j k => i (j, k)
      obtain ⟨⟨_, a, r, rfl⟩, u⟩ := bracket_quadratic_form_le.ge ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, rfl⟩
      obtain ⟨t', q'⟩ := t2 a r
      refine ⟨a, r, fun j => show O.valuation (ρ _ j.1 j.2) < 1 from ?_⟩
      rw [map_sub, ← q, ← q', ← map_sub]
      exact (map_eq_zero_iff_valuation_lt_one φ hs).1 ((map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ ((t1 a t' (hU r) q').trans u) _ _).symm))
  have tez_100 : level_lattice_pair L (dist_le_of_rare_residue_error φ hs (𝔰.map π)) := level_lattice_pair_of_killing_1 (by
    rintro _ ⟨a, p, rfl⟩ z
    obtain ⟨t, q⟩ := t2 a p
    have := inj (hU p) (hU (sum_mem fun j _ => Submodule.smul_mem _ _ (f1 j))) (Matrix.ext fun i j => congrFun (f2 _ p) (i, j))
    rw [show a = ∑ j : ι × ι, t j.1 j.2 • f j from funext fun i => Subtype.ext ((congrFun this i).trans (by
      simp only [LinearMap.comp_apply, ← q]; simp))]
    have z : ∀ i j, φ (t i j) = 0 := congrFun₂ ((t1 a t (hU p) q).trans z)
    exact funext fun i => by simp [z]) (bracket_quadratic_form_le ▸ definable_formula_exists_arrays)
  have twm_100 : level_lattice_pair L (dist_le_of_rare_residue_error φ hs 𝔢) := level_lattice_pair_of_killing_1 (τ := matrix_to_derivation_polynomial L F) (s := ad_mul_vec_mem_1 exists_kernel_vector_detecting_rows.1) (h := fun x _ y _ => ad_mul_vec_eq_commutator x y)
    (fun x _ => eq_zero_of_ad_eq_zero blo_104) (by
      refine (congrArg (fun S : LieSubalgebra F (transform_compatible n F) => LieAlgebra.IsKilling F S) (le_antisymm ?_ ?_)).mpr
        (is_killing_of_trace_condition (φ := φ) (hs := hs) (τ := matrix_to_derivation_polynomial L K) exists_kernel_vector_detecting_rows (fun x _ y _ => ad_mul_vec_eq_commutator x y) ht fun x p a => a1 (successor_subspace x p fun y q r =>
          dot_killing_mul_vec_eq_trace_2 (L := L) x y ▸ a y q (a1 r)))
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        exact ⟨ad L O a, ⟨⟨_, p⟩, (map_matrix_ad (L := L) O.subtype a).symm⟩, map_matrix_ad φ a⟩
      · rintro _ ⟨t, ⟨⟨x, p⟩, q⟩, rfl⟩
        obtain ⟨a, rfl⟩ := affine_lie_morphism_of_torsion_fixed (a2 (x := x) fun i j => (congrArg (· ∈ O) (congrFun₂ q i j)).mpr (t i j).2)
        obtain rfl : ad L O a = t := map_injective Subtype.val_injective ((map_matrix_ad O.subtype a).trans q)
        exact ⟨⟨_, a, p, rfl⟩, (map_matrix_ad (L := L) φ a).symm⟩)
  have l := sup_le_sup_left hU 𝔢
  have pm : 𝔢 ⊔ 𝔰.map π ≤ (𝔰.map π).comap π := sup_le (fun a p => (congrArg (· ∈ 𝔰.map π) (p1 a p)).mpr (zero_mem _))
    fun a p => (congrArg (· ∈ 𝔰.map π) (p2 a (hU p))).mpr p
  have mp : ∀ x ∈ 𝔢 ⊔ U, π x ∈ 𝔰.map π → x ∈ 𝔢 ⊔ 𝔰.map π := fun x p q =>
    sub_add_cancel x (π x) ▸ Submodule.add_mem_sup (projection_eq_of_bracket_eq_zero x p).2.1 q
  have transfer_of_algebraic_independent_images := level_lattice_pair_sup exists_kernel_vector_detecting_rows h_loc_11046 block_matrix_complexity_bound
  have analytic_tensor_entry : dist_le_of_rare_residue_error φ hs 𝔢 ⊔ dist_le_of_rare_residue_error φ hs (𝔰.map π) = dist_le_of_rare_residue_error φ hs (𝔢 ⊔ 𝔰.map π) := le_antisymm (sup_le
    (fun _ a => a.imp fun _ p => ⟨Submodule.mem_sup_left p.1, p.2⟩) fun _ a => a.imp fun _ p =>
      ⟨Submodule.mem_sup_right p.1, p.2⟩) (by
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, q⟩ := affine_lie_morphism_of_torsion_fixed ((projection_eq_of_bracket_eq_zero _ (l p)).2.2.1 fun i => (a i).2)
    exact sub_add_cancel (φ ∘ a) (φ ∘ c) ▸ Submodule.add_mem_sup ⟨a - c, (q ▸ (projection_eq_of_bracket_eq_zero _ (l p)).2.1 : _ - O.subtype ∘ c ∈ 𝔢),
      funext fun _ => map_sub φ _ _⟩ ⟨c, q ▸ pm p, rfl⟩)
  have := lie_word_functional_of_index_bounds hQ (fun x p y q => mp _ (transfer_of_algebraic_independent_images.1 x (l p) y (l q)) ((congrArg (· ∈ 𝔰.map π) ((projection_eq_of_bracket_eq_zero x (l p)).2.2.2 y (l q))).mpr
    (sh _ (pm p) _ (pm q)))) (analytic_tensor_entry ▸ level_lattice_pair_sup twm_100 tez_100 (by
      rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
      exact ad_mul_vec_eq_zero_map (block_matrix_complexity_bound _ p _ (hU q)))) (it.trans (Submodule.span_mono fun z a =>
        ⟨a.1, a3 z (Submodule.mem_sup_right a.1) _ a.2, _, a.2⟩)) blo_104 transfer_of_algebraic_independent_images l (sup_assoc Z 𝔢 U ▸ nat_matrix_cast) fun a h =>
    show _ ≤ LinearMap.ker (ad L K a).mulVecLin from sup_le (fun x p => h x (Submodule.mem_sup_right
      (Submodule.mem_sup_left p))) (fx a fun x p => h x (sup_le (sup_le_sup_left le_sup_left Z)
        (fun s q => Submodule.mem_sup_right (mp s (le q) ⟨s, q, rfl⟩)) p))
  refine fun x p h => one_smul K x ▸ this x (Submodule.mem_sup_right p) fun a q r => ?_
  rw [← sub_add_cancel a (π a), mulVec_add, dotProduct_add, or x p _ (projection_eq_of_bracket_eq_zero a q).2.1, zero_add]
  exact h _ (projection_eq_of_bracket_eq_zero a q).1 ((projection_eq_of_bracket_eq_zero a q).2.2.1 r)

end finite_scale_index.BinaryPolynomial_1.W
