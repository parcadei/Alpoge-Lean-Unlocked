import P.ExistsLocalAnalyticTest_M73067
import P.InvariantSiegelFamily_M85262
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsGeometricBoundOfGenerators_M57893
import P.MapPowAndAevalOfMapMulRight_M29272

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Metric Polynomial finite_scale_index.L
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
variable {D : IsHypersurfacePresentation} {V : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} {N N' : ℕ} {α α' : transform_compatible D.n ℚ}

theorem coordinate_map_mul_vec {n : ℕ} (A B : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (A * B) = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem of_real_matrix_mul_1 (α β : transform_compatible D.n ℚ) : com_124 (α * β) = com_124 α * com_124 β := Matrix.map_mul (f := Rat.castHom ℂ)
variable (D) in
structure RationalAutomorphismLevel (N : ℕ) (α : transform_compatible D.n ℚ) : Prop where
  hom : D.Hom D α
  det : α.det ≠ 0
  int : 0 < N ∧ ∃ A, pairing_condition_of_abs_det_le A = (N : ℚ) • α
theorem RationalAutomorphismLevel.mul (h : RationalAutomorphismLevel D N α) (h' : RationalAutomorphismLevel D N' α') : RationalAutomorphismLevel D (N * N') (α * α') := by
  obtain ⟨a, A, e⟩ := h.int
  obtain ⟨a', A', e'⟩ := h'.int
  refine ⟨⟨SurjectiveParabolicLieEndomorphism.mul h.hom.1 h'.hom.1, fun y hy => ?_⟩, (det_mul _ _).trans_ne (mul_ne_zero h.det h'.det), mul_pos a a', A * A', ?_⟩
  · show exists_positive_trace_ratio (α * α') *ᵥ y ∈ D.X
    rw [matrix_transform_mul_1, ← mulVec_mulVec]
    exact h.hom.2 _ (h'.hom.2 y hy)
  · rw [coordinate_map_mul_vec, e, e', smul_mul_smul_comm, Nat.cast_mul]
theorem RationalAutomorphismLevel.inv_height_bound_iff_mul_mem {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) : RationalAutomorphismLevel D 1 (inv_height_bound_iff_mul_mem γ) :=
  ⟨⟨mul_ad_eq_ad_mul h, fun y hy => (congrFun (local_approximation_bound.action_matrix_mul_vec γ) y).symm ▸ local_approximation_bound.aeval_mem_valuation_subring_2 h hy⟩, (isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul (R := ℚ) γ).1).ne_zero,
    one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
theorem RationalAutomorphismLevel.exi_145 (h : RationalAutomorphismLevel D N α) : polynomial_ideal_point_set_condition ((scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2 * N) α := by
  obtain ⟨a, A, e⟩ := h.int
  have com_109 : ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)
  have bounded_complexity_polynomial_locus : ∀ (k : ℤ) (M : transform_compatible D.n ℤ), pairing_condition_of_abs_det_le (k • M) = (k : ℚ) • pairing_condition_of_abs_det_le M := fun k M => Matrix.ext fun i j => Int.cast_mul _ _
  have u := mul_nonsing_inv α h.det.isUnit
  have shifted_commutator_sandwich_eq_zero : αᵀ * pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ) = pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ) * α⁻¹ := by
    have : αᵀ * pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ) * α = pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ) := SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.hom.1 u
    rw [← mul_one (αᵀ * _), ← u, ← mul_assoc, this]
  have mul_106 : pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ).adjugate * pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ) = ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) • 1 := by
    rw [← coordinate_map_mul_vec, adjugate_mul, bounded_complexity_polynomial_locus]; exact congrArg _ (Matrix.map_one _ Int.cast_zero Int.cast_one)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : pairing_condition_of_abs_det_le Aᵀ = (N : ℚ) • αᵀ := congrArg transpose e
  have c : (((scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2 * N : ℕ) : ℚ) = (scaled_mul_mem_filtration D.L ℤ).det * ((scaled_mul_mem_filtration D.L ℤ).det * N) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]
  refine ⟨mul_pos (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 com_109)) 2) a, h.det, (scaled_mul_mem_filtration D.L ℤ).det • (scaled_mul_mem_filtration D.L ℤ).det • A,
    (scaled_mul_mem_filtration D.L ℤ).det • ((scaled_mul_mem_filtration D.L ℤ).adjugate * (Aᵀ * scaled_mul_mem_filtration D.L ℤ)), ?_, ?_⟩
  · rw [bounded_complexity_polynomial_locus, bounded_complexity_polynomial_locus, e, c, mul_smul, mul_smul]
  · rw [bounded_complexity_polynomial_locus, coordinate_map_mul_vec, coordinate_map_mul_vec, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, smul_mul_assoc, shifted_commutator_sandwich_eq_zero, mul_smul_comm, ← mul_assoc, mul_106, smul_mul_assoc, one_mul, c, mul_smul, mul_smul,
      smul_comm (N : ℚ)]

theorem completion_limit_of_lie_relations (o : D.lie_subspace_compatible V y) {a : complex_coordinate_condition D.n ℚ} (ha : a ∈ V) (h : α ∈ Algebra.adjoin ℚ {ad D.L ℚ a})
    (f : ∀ b, ad D.L ℚ a *ᵥ b = 0 → α *ᵥ b = b) {x : complex_coordinate_condition D.n ℝ} (hx : x - y ∈ derivation_residue_set V) : exists_positive_trace_ratio α *ᵥ x - y ∈ derivation_residue_set V := by
  rcases eq_or_ne a 0 with rfl | a0
  · rw [show α = 1 from ext_iff_mulVec.2 fun b => (f b (by rw [ad_zero_2, zero_mulVec])).trans (one_mulVec b).symm, trace_ratio_one, one_mulVec]
    exact hx
  have st : ∀ v ∈ derivation_residue_set V, exists_positive_trace_ratio (ad D.L ℚ a) *ᵥ v ∈ derivation_residue_set V := fun v wed_100 => by rw [← ad_rat_cast_2]; exact lie_sub_of_sub o.2.1 _ (rational_cast_mem_real_span ha) v wed_100
  have s0 : exists_positive_trace_ratio (ad D.L ℚ a) *ᵥ x ∈ derivation_residue_set V := by
    rw [← sub_add_cancel x y, mulVec_add]
    refine add_mem (st _ hx) ?_
    rw [← ad_rat_cast_2, ad_mul_vec_eq_neg_swap]
    exact neg_mem (o.2.2 a ha)
  have k : ∃ c : ℚ, α *ᵥ a = c • a ∧ exists_positive_trace_ratio α *ᵥ x - (c : ℝ) • x ∈ derivation_residue_set V ∧ ∀ v ∈ derivation_residue_set V, exists_positive_trace_ratio α *ᵥ v ∈ derivation_residue_set V := by
    clear f
    induction h using Algebra.adjoin_induction with
    | mem β m =>
      obtain rfl := Set.mem_singleton_iff.1 m
      exact ⟨0, (ad_mul_vec_self_1 a).trans (zero_smul _ _).symm, by rwa [Rat.cast_zero, zero_smul, sub_zero], st⟩
    | algebraMap r =>
      have e : ∀ v : complex_coordinate_condition D.n ℝ, exists_positive_trace_ratio (algebraMap ℚ (transform_compatible D.n ℚ) r) *ᵥ v = (r : ℝ) • v := fun v => by
        rw [algebraMap_eq_diagonal, exists_positive_trace_ratio, diagonal_map Rat.cast_zero]
        exact funext fun i => mulVec_diagonal _ _ _
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by rw [e, sub_self]; exact zero_mem _,
        fun v wed_100 => by rw [e]; exact Submodule.smul_mem _ _ wed_100⟩
    | add β β' _ _ i i' =>
      obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      have e : exists_positive_trace_ratio (β + β') = exists_positive_trace_ratio β + exists_positive_trace_ratio β' := Matrix.ext fun _ _ => Rat.cast_add _ _
      refine ⟨c + d, by rw [add_mulVec, c1, d1, add_smul], ?_, fun v wed_100 => by rw [e, add_mulVec]; exact add_mem (curve_point_vanishing_of_fiber_hypotheses v wed_100) (d3 v wed_100)⟩
      rw [e, add_mulVec, Rat.cast_add, add_smul, add_sub_add_comm]
      exact add_mem c2 d2
    | mul β β' _ _ i i' =>
      obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      refine ⟨d * c, by rw [← mulVec_mulVec, d1, mulVec_smul, c1, mul_smul], ?_,
        fun v wed_100 => by rw [matrix_transform_mul_1, ← mulVec_mulVec]; exact curve_point_vanishing_of_fiber_hypotheses _ (d3 v wed_100)⟩
      have := add_mem (curve_point_vanishing_of_fiber_hypotheses _ d2) (Submodule.smul_mem _ (d : ℝ) c2)
      rwa [mulVec_sub, mulVec_smul, smul_sub, sub_add_sub_cancel, mulVec_mulVec, ← matrix_transform_mul_1, smul_smul, ← Rat.cast_mul] at this
  obtain ⟨c, c1, c2, -⟩ := k
  obtain rfl : 1 = c := smul_left_injective ℚ a0 ((one_smul _ _).trans ((f a (ad_mul_vec_self_1 a)).symm.trans c1))
  rw [Rat.cast_one, one_smul] at c2
  rw [← sub_add_sub_cancel _ x]
  exact add_mem c2 hx

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
