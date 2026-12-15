import P.PermutedCoordinateValuationGap_M68241
import P.ExistsExponentialCountingParameters_M64142
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.analytic_on_complex_ball (sum_100)

theorem encard_ge_of_short_vector (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : summable_orbit_majorant_condition := fun D => by
  obtain ⟨c, u, exists_injective_matrix_extension, h⟩ := (analytic_on_complex_ball.P.exists_exponential_counting_parameters (M := 3) ⟨cn, L.hypersurface_analytic_matrix_condition, L.zilber_pink_height_bound_holds_2, L.lie_norm_bound, matrix_reduction_of_auxiliary_bounds, L.canonical_heights⟩ (analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D))).sum
  obtain ⟨C, c', hC, -⟩ := (cn D).2.2.2.2
  refine ⟨c, fun γ => (1 + C) ^ c * u γ, exists_injective_matrix_extension.mul_left _, fun y hy γ => ?_⟩
  obtain ⟨a, b, d, -, e⟩ := hC _ (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level γ.2) hy)
  have C0 : 0 ≤ 1 + C := add_nonneg zero_le_one ((norm_nonneg _).trans e)
  have k : sum_100 D (arithmeticAction_1 γ.1 y) ≤ (1 + ‖y‖) * ((1 + C) * ((1 + ‖y‖) * (1 + ‖arithmeticAction_1 γ.1 y‖))⁻¹) := by
    rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine (pow_le_pow_left₀ a.le k c).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h γ y hy) (pow_nonneg C0 _)) (by positivity)

end finite_scale_index.Z.PolynomialDifferentials_2
