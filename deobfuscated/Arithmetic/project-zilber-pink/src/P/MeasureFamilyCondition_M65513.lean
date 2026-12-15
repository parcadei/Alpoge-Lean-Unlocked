import P.CoordinateFormNonneg_M39762
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open Metric
theorem measure_family_condition_3 : measure_family_condition := by
  unfold measure_family_condition uniform_presentation_condition
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := transposed_row_height_le N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ eva_108 h3
    have has_matrix_derivative_at_ratio : 0 ≤ deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) := coordinate_form_nonneg D hT.1 _
    constructor
    · have h := torsion_free_of_three_dvd_level N D X hn hS hX M Z y hT γ hγ eva_108 h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) has_matrix_derivative_at_ratio)
    · have h := level_le_of_nontrivial_element N D X hn hS hX M Z y hT γ hγ eva_108
      refine h.trans ?_
      have h_prime_12 : (1 : ℝ) ≤ 1 + deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_prime_12 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)
end finite_scale_index.polynomial_differentiation_condition_1
