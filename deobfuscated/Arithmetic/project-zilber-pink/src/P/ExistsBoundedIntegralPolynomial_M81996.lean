import P.EtaleSolutionProductRatio_M56055
import P.RootCorootSpan_M64872
import P.EquivariantDomainMap_M96860
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
variable {n m : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {U V W : RootCorootAxioms n} {A B π : transform_compatible n ℚ} {x y : complex_coordinate_condition n K}

theorem intertwine_aeval_1 {A : transform_compatible n K} {B : transform_compatible m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (P : K[X]) :
    W * aeval A P = aeval B P * W := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, intertwines_pow_1 h]
theorem proj (hk : (scaled_mul_mem_filtration L ℚ).det ≠ 0) (nd : ∀ w ∈ U, (∀ a ∈ U, w ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ a = 0) → w = 0) :
    ∃ π : transform_compatible n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ (∀ a ∈ U, π *ᵥ a = a) ∧ πᵀ * scaled_mul_mem_filtration L ℚ = scaled_mul_mem_filtration L ℚ * π := by
  choose u hu using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' (scaled_mul_mem_filtration L ℚ)).domRestrict₁₂ U U)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (nd _ w.2 fun a m =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩))) (toBilin' (scaled_mul_mem_filtration L ℚ) (Pi.single i 1) ∘ₗ U.subtype)
  obtain ⟨π, p1, p2⟩ : ∃ π : transform_compatible n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ a ∈ U, πᵀ *ᵥ scaled_mul_mem_filtration L ℚ *ᵥ a = scaled_mul_mem_filtration L ℚ *ᵥ a :=
    ⟨(of fun i => (u i).1)ᵀ, fun x => by
      rw [mulVec_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => U.smul_mem _ (u i).2, fun a m => funext fun i =>
      (toBilin'_apply' (scaled_mul_mem_filtration L ℚ) (u i).1 a).symm.trans ((LinearMap.congr_fun (hu i) ⟨a, m⟩).trans
        ((toBilin'_apply' (scaled_mul_mem_filtration L ℚ) (Pi.single i 1) a).trans (single_one_dotProduct _ _)))⟩
  have auxiliary_polynomial_substitution_1 : (scaled_mul_mem_filtration L ℚ)ᵀ = scaled_mul_mem_filtration L ℚ := finite_scale_index.L.exists_endomorphism_of_transcendence_basis fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, trace_mul_comm]
  have e : πᵀ * scaled_mul_mem_filtration L ℚ * π = scaled_mul_mem_filtration L ℚ * π := ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, p2 _ (p1 x)]
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_mul, auxiliary_polynomial_substitution_1, transpose_transpose, ← mul_assoc, e] at e'
  exact ⟨π, p1, fun a m => mulVec_injective_of_det_ne_zero hk (by rw [mulVec_mulVec, e', ← mulVec_mulVec, p2 a m]), e'.symm⟩
variable [CharZero K]
theorem exists_bounded_integral_polynomial {P : ℚ[X]} (h : aeval A P = 0) : aeval (A.map (Rat.cast : ℚ → K)) (P.map (algebraMap ℚ K)) = 0 := by
  rw [aeval_map_algebraMap, show A.map Rat.cast = (Algebra.ofId ℚ K).mapMatrix A from
    Matrix.ext fun _ _ => (eq_ratCast (algebraMap ℚ K) _).symm, aeval_algHom_apply, h, map_zero]
theorem coeff_map_mul_mem (A : transform_compatible n ℚ) (x : complex_coordinate_condition n ℚ) : A.map Rat.cast *ᵥ le_iterate_succ_of_le_cube K x = le_iterate_succ_of_le_cube K (A *ᵥ x) :=
  funext fun i => ((Rat.castHom K).map_mulVec A x i).symm
theorem linear_map_comp_mul_vec (φ : K →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (x : complex_coordinate_condition n K) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) := by
  funext i
  show φ (∑ j, (A i j : K) * x j) = ∑ j, A i j * φ (x j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.smul_def, φ.map_smul, smul_eq_mul]
theorem maps_root_coroot_span_into {S : Submodule K (complex_coordinate_condition n K)} {g : transform_compatible n K} (h : ∀ a ∈ U, g *ᵥ le_iterate_succ_of_le_cube K a ∈ S) (m : x ∈ root_coroot_span K U) : g *ᵥ x ∈ S :=
  (Submodule.span_le (p := S.comap g.mulVecLin)).2 (by rintro _ ⟨a, m, rfl⟩; exact h a m) m
theorem fixes_span_of_fixes_generators (h : ∀ a ∈ U, A *ᵥ a = a) (m : x ∈ root_coroot_span K U) : A.map Rat.cast *ᵥ x = x := by
  have := maps_root_coroot_span_into (S := ⊥) (g := A.map Rat.cast - 1) (fun a m => by
    rw [sub_mulVec, coeff_map_mul_mem, h a m, one_mulVec, sub_self]; exact zero_mem _) m
  rwa [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem fixed_mem_span_of_base_change (h : ∀ a, A *ᵥ a = a → a ∈ U) (e : A.map Rat.cast *ᵥ x = x) : x ∈ root_coroot_span K U :=
  finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun φ => h _ (by rw [← linear_map_comp_mul_vec, e])
theorem bracket_mem_of_generators {S : Submodule K (complex_coordinate_condition n K)} (h : ∀ a ∈ U, ∀ b ∈ U, le_iterate_succ_of_le_cube K (ad L ℚ a *ᵥ b) ∈ S) (m : x ∈ root_coroot_span K U) (m' : y ∈ root_coroot_span K U) :
    ad L K x *ᵥ y ∈ S := maps_root_coroot_span_into (fun a u => by
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap]
  exact neg_mem (maps_root_coroot_span_into (fun b v => by
    rw [show ad L K (le_iterate_succ_of_le_cube K a) = _ from (map_matrix_ad (Rat.castHom K) a).symm]; exact (coeff_map_mul_mem (K := K) _ b).symm ▸ h a u b v) m)) m'

theorem mem_of_scaled_integral (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : inverse_mul_vec_mem_root_coroot_span := fun D U y 𝔱 x ρ hU ⟨a₀, u1, mem_subfield_of_algebraic_sequence⟩ mt it mul_le_small_rpow F _ _ a g ha e hg z hz => by
  have hk := finite_scale_index.L.killing_det_ne_zero (R := ℚ) D.mem
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := proj hk fun w => local_approximation_bound.eq_zero_of_residue_pairings (local_approximation_bound.lie_compatible_of_small_range hU)
  have transpose_mul_form_eq_form_mul : ∀ a, π *ᵥ a = a → a ∈ U := fun a e => e ▸ p1 a
  have sep := (weighted_projectors_mul_inverse D x mt.1.1 ρ it.1.1 it.2.1 (LinearMap.mem_eqLocus.1 ((finite_scale_index.L.mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio ρ).mulVecLin .id)).2
    (fun a m => (finite_scale_index.L.lifted_matrix_mul_vec ρ a).trans (congrArg cartier_operator_of_perfect_field (it.2.2 a m))) mt.1.2.2))).2.1
  have i := mul_nonsing_inv a ((isUnit_iff_isUnit_det a).1 ha.1)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have c1 : ∀ A : transform_compatible D.n ℚ, ι.mapMatrix (A.map Rat.cast) = A.map Rat.cast := fun A => Matrix.ext fun _ _ => map_ratCast ι _
  have c2 : ∀ (A : transform_compatible D.n F) v, ι ∘ (A *ᵥ v) = ι.mapMatrix A *ᵥ (ι ∘ v) := fun A v => funext (ι.map_mulVec A v)
  have curve_point_vanishing_of_fiber_hypotheses : ∀ v : complex_coordinate_condition D.n ℚ, ι ∘ le_iterate_succ_of_le_cube F v = le_iterate_succ_of_le_cube K v := fun v => funext fun _ => map_ratCast ι _
  refine fixed_mem_span_of_base_change transpose_mul_form_eq_form_mul (ι.injective.comp_left (show ι ∘ _ = ι ∘ _ from ?_))
  replace hg : ∀ z ∈ U, ι.mapMatrix g *ᵥ le_iterate_succ_of_le_cube K z ∈ root_coroot_span K U := fun z m => fixed_mem_span_of_base_change transpose_mul_form_eq_form_mul (by
    rw [← curve_point_vanishing_of_fiber_hypotheses, ← c2, ← c1, ← c2, fixes_span_of_fixes_generators p2 (hg z m)])
  replace e := congrArg ι.mapMatrix e
  replace i := congrArg ι.mapMatrix i
  replace ha : Lie.ProductFieldAutomorphism D.L (ι.mapMatrix a) := product_field_automorphism_map ι ha
  rw [map_mul, map_mul, c1] at e
  rw [map_mul, map_one] at i
  rw [c2, c2, c1, curve_point_vanishing_of_fiber_hypotheses]
  generalize ι.mapMatrix a = a, ι.mapMatrix a⁻¹ = b, ι.mapMatrix g = g at hg e i ha
  have weighted_polynomial_degree := mulVec_injective_of_isUnit ha.1
  have bracket_quadratic_form_le : ∀ v : complex_coordinate_condition D.n K, π.map Rat.cast *ᵥ v ∈ root_coroot_span K U := fun v => finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun φ => by rw [linear_map_comp_mul_vec]; exact p1 _
  have definable_formula_exists_arrays : ∀ A : transform_compatible D.n K, (∀ v ∈ root_coroot_span K U, A *ᵥ v ∈ root_coroot_span K U) → π.map Rat.cast * (A * π.map Rat.cast) = A * π.map Rat.cast :=
    fun A h => ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, fixes_span_of_fixes_generators p2 (h _ (bracket_quadratic_form_le v))]
  have f1 : ∀ m : ℕ, 0 < m → ∀ v, g ^ m *ᵥ v = v → a *ᵥ v ∈ root_coroot_span K 𝔱 := fun m o v c => fixed_mem_span_of_base_change (mul_le_small_rpow m o) (by
    rw [show (ρ ^ m).map Rat.cast = ρ.map Rat.cast ^ m from map_pow (Rat.castHom K).mapMatrix ρ m, mulVec_mulVec, ← intertwines_pow_1 e.symm,
      ← mulVec_mulVec, c])
  have f2 : ∀ v, a *ᵥ v ∈ root_coroot_span K 𝔱 → g *ᵥ v = v := fun v c => weighted_polynomial_degree (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, fixes_span_of_fixes_generators it.2.2 c])
  have k : (Rat.castHom K).mapMatrix (scaled_mul_mem_filtration D.L ℚ) = scaled_mul_mem_filtration D.L K := Matrix.ext fun _ _ => Rat.cast_intCast _
  have r := product_field_automorphism_map (Rat.castHom K) (⟨(isUnit_iff_isUnit_det ρ).2 it.2.1.isUnit, it.1.1⟩ : Lie.ProductFieldAutomorphism D.L ρ)
  refine exists_quartic_duplication_matrix (g := g) hk (by simpa only [one_mul] using definable_formula_exists_arrays 1 fun v m => by rwa [one_mulVec]) ?_ (fun u => definable_formula_exists_arrays _ fun v => bracket_mem_of_generators
    (fun a m b m' => Submodule.subset_span ⟨_, hU.2.1 a m b m', rfl⟩) (bracket_quadratic_form_le u)) ((coeff_map_mul_mem π a₀).trans (congrArg _ (p2 _ u1)))
    (fun b c => fixes_span_of_fixes_generators p2 (finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun φ => mem_subfield_of_algebraic_sequence _ ?_)) ?_ ?_ (definable_formula_exists_arrays g fun _ => maps_root_coroot_span_into hg) (fun m o v c => f2 v (f1 m o v c))
    (fun v w c c' => weighted_polynomial_degree ?_) (f2 _ ?_)
  · have := congrArg (Rat.castHom K).mapMatrix projection_eq_of_bracket_eq_zero
    rwa [map_mul, map_mul, k] at this
  · rw [← linear_map_comp_mul_vec, show (ad D.L ℚ a₀).map Rat.cast = ad D.L K (le_iterate_succ_of_le_cube K a₀) from map_matrix_ad (Rat.castHom K) a₀, c]
    exact funext fun _ => φ.map_zero
  · rw [← one_mul g, ← mul_eq_one_comm.1 i, mul_assoc, ← e]
    exact ⟨(IsUnit.of_mul_eq_one_right _ i).mul (r.1.mul ha.1), SurjectiveParabolicLieEndomorphism.mul (SurjectiveParabolicLieEndomorphism.exi_104 ha.2 i) (SurjectiveParabolicLieEndomorphism.mul r.2 ha.2)⟩
  · refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' g) (sep.map (f := algebraMap ℚ K)).squarefree
      ?_).iSup_eigenspace_eq_top
    rw [aeval_algHom_apply, ha.1.mul_left_cancel ((intertwine_aeval_1 e.symm _).trans (by
      rw [exists_bounded_integral_polynomial (minpoly.aeval ℚ ρ), zero_mul, mul_zero]) : _ = a * 0), map_zero]
  · rw [SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion ha.2, mulVec_zero]
    exact bracket_mem_of_generators (S := ⊥) (fun a m b m' => by rw [(mt.2 b).1 m' a m]; exact funext fun _ => Rat.cast_zero)
      (f1 1 one_pos v (by rwa [pow_one])) (f1 1 one_pos w (by rwa [pow_one]))
  · rw [mulVec_mulVec, i, one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end finite_scale_index.RankedValueSpace.B
