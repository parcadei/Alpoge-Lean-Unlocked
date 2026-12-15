import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex

variable {g : ℕ}

private lemma exists_common_positive_denominator_1 {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have matrix_comparison_of_local_data : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ matrix_comparison_of_local_data, Rat.num_div_den]

private lemma rational_shift_transformation (exists_independent_descent : height_condition) (analytic_independence_2 : equivariant_analytic_independence_condition) (γ : GermExpressionBound g) (hγ : congruent_at_prime 4 γ.1 1) (τ : WittCoordinateLift g)
    (hτ : τ ∈ exi_130 g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : coordinate_linear_map_2 g → ℚ,
      period_point_functional τ (fun i => (y i : ℂ)) = κ * period_point_functional (arithmeticAction_1 γ.1 τ) (integral_matrix_over_ring ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, com_102⟩ := ((exists_independent_descent g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := exists_common_positive_denominator_1 y
  have h := com_102 N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (analytic_independence_2 g).1, (analytic_independence_2 g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, integral_matrix_over_ring, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma analytic_at_sym_transform (analytic_independence_2 : equivariant_analytic_independence_condition) {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (y : coordinate_linear_map_2 g → ℂ) :
    AnalyticAt ℂ (period_point_functional (sym v)) y :=
  ((analytic_independence_2 g).2 v wed_100 y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma symplectic_mul_form_mul_transpose (γ : GermExpressionBound g) :
    integral_matrix_over_ring ℂ γ * Matrix.J (Fin g) ℂ * (integral_matrix_over_ring ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have blo_104 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [blo_104] at h
  exact h

private lemma symmetric_frame_transformation (analytic_independence_2 : equivariant_analytic_independence_condition) (γ : GermExpressionBound g) {v v' : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) (hv' : v' ∈ weight_submonoid g)
    (j : WittCoordinateLift g) (hP : integral_matrix_over_ring ℂ γ * fromRows (sym v) (1 : WittCoordinateLift g) = fromRows (sym v') (1 : WittCoordinateLift g) * j)
    (κ : ℂ) (h_loc_3150 : ∀ y, period_point_functional (sym v) y = κ * period_point_functional (sym v') (integral_matrix_over_ring ℂ γ *ᵥ y)) (y : coordinate_linear_map_2 g → ℂ) :
    j *ᵥ lifted_complex_coordinate (sym v) y = κ • lifted_complex_coordinate (sym v') (integral_matrix_over_ring ℂ γ *ᵥ y) := by
  set A := integral_matrix_over_ring ℂ γ with hA
  set local_section_transform := Matrix.J (Fin g) ℂ with h_mem_999
  let L : (coordinate_linear_map_2 g → ℂ) →L[ℂ] (coordinate_linear_map_2 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (period_point_functional (sym v')) (fderiv ℂ (period_point_functional (sym v')) (L y)) (L y) :=
    (analytic_at_sym_transform analytic_independence_2 hv' (L y)).differentiableAt.hasFDerivAt
  have has_deriv_at_radial_eval : ∀ η, fderiv ℂ (period_point_functional (sym v)) y η = κ * fderiv ℂ (period_point_functional (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have h_loc_24996 : period_point_functional (sym v) = fun y => κ * (period_point_functional (sym v') ∘ L) y := funext fun y => h_loc_3150 y
    rw [h_loc_24996, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ lifted_complex_coordinate (sym v) y + (period_point_functional (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : WittCoordinateLift g) *ᵥ lifted_complex_coordinate (sym v') (A *ᵥ y) +
    (period_point_functional (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : local_section_transform *ᵥ X = κ • (Aᵀ *ᵥ (local_section_transform *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := has_deriv_at_radial_eval u
    rw [((analytic_independence_2 g).2 v wed_100 y).2.2.1 u, ((analytic_independence_2 g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have shifted_commutator_sandwich_eq_zero : (local_section_transform *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (local_section_transform *ᵥ X) := dotProduct_comm _ _
    have mul_106 : (κ • (Aᵀ *ᵥ (local_section_transform *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (local_section_transform *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [shifted_commutator_sandwich_eq_zero, mul_106]
    rw [← h_mem_999, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have h_le_5470 : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * local_section_transform) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * local_section_transform * local_section_transform = -A := by rw [mul_assoc, h_mem_999, J_squared, mul_neg, mul_one]
    have dot_product_singleton_words : A * local_section_transform * (Aᵀ * local_section_transform) = -1 := by rw [← mul_assoc, hA, h_mem_999, symplectic_mul_form_mul_transpose, J_squared]
    rw [m1, dot_product_singleton_words, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have h_loc_2631 : fromRows (sym v') (1 : WittCoordinateLift g) *ᵥ (j *ᵥ lifted_complex_coordinate (sym v) y) =
      fromRows (sym v') (1 : WittCoordinateLift g) *ᵥ (κ • lifted_complex_coordinate (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, h_loc_3150 y, mul_div_assoc] at h_le_5470
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel h_le_5470
  funext i
  have := congrFun h_loc_2631 (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem continuous_family_independence : analytic_basis_condition := by
  intro exists_independent_descent deriv_eq_sub_base_value analytic_criterion analytic_independence_2 finite_analytic_condition_3 g γ hγ v wed_100
  obtain ⟨hden, hv', hP, -⟩ := (deriv_eq_sub_base_value g).2.2.2 γ v wed_100
  have hτ' : sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) := ((analytic_criterion g v).2 γ hden).2.1
  obtain ⟨κ, hκ, log_height_rat_cast_le_1⟩ := rational_shift_transformation exists_independent_descent analytic_independence_2 γ hγ (sym v) wed_100
  rw [← hτ'] at log_height_rat_cast_le_1
  let L : (coordinate_linear_map_2 g → ℂ) →L[ℂ] (coordinate_linear_map_2 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (integral_matrix_over_ring ℂ γ))
  have hL : ∀ y, L y = integral_matrix_over_ring ℂ γ *ᵥ y := fun y => rfl
  have h_loc_3150 : ∀ y, period_point_functional (sym v) y = κ * period_point_functional (sym (act_on_analytic_coordinates γ v)) (integral_matrix_over_ring ℂ γ *ᵥ y) := by
    have h0 := finite_analytic_condition_3 (coordinate_linear_map_2 g) (fun y => period_point_functional (sym v) y - κ * period_point_functional (sym (act_on_analytic_coordinates γ v)) (L y))
      (fun y _ => (analytic_at_sym_transform analytic_independence_2 wed_100 y).sub
        (analyticAt_const.mul ((analytic_at_sym_transform analytic_independence_2 hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (log_height_rat_cast_le_1 y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨h_loc_3150 y, symmetric_frame_transformation analytic_independence_2 γ wed_100 hv' _ hP κ h_loc_3150 y⟩⟩

end SiegelGeometry.holds_for_admissible_forms
