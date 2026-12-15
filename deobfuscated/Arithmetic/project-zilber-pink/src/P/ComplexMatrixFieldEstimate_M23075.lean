import P.ExistsQuarticDuplicationMatrix_M76206
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
import P.PadicComplexValuationPartialDeriv_M27617
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (BoundedCentralizerWitness valuative_differential_condition bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation Int)
open analytic_on_complex_ball (smooth_continuity_condition_2 local_parameter wit_100)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open Z.PolynomialDifferentials_2 (lift_satisfies_family_condition product_automorphism_of_real_1 real_pair_transform_of_mul_vec)
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
variable (s' : valuative_differential_condition H) (s : valuative_differential_condition D) (b : bounded_presentation_embedding H D φ N X)
include s' s b
omit s' s b
variable (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) (split_frame_polynomial_bound : differential_integrality_property) (red : valuation_reduction_principle) (witt_linear_map : F.multivariate_polynomial_data_condition) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (bp : analytic_on_complex_ball.linear_relations_analytic_matrix_condition) (sl : analytic_on_complex_ball.analytic_matrix_condition) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type)
  (fg : differential_integrality_1) (exists_adic_lift_of_saturated : bounded_level_intertwining_lift)
include cn k split_frame_polynomial_bound red witt_linear_map h_loc_2298 bp sl matrix_lattice_of_coprime_level fg exists_adic_lift_of_saturated
theorem complex_matrix_field_estimate : matrix_linear_independence_condition := fun n => (exists_adic_lift_of_saturated n).projective_point_condition_mono fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, bracket_quadratic_form_le, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := differential_integrality_of_adic_lift cn k split_frame_polynomial_bound red witt_linear_map h_loc_2298 bp sl matrix_lattice_of_coprime_level fg exists_adic_lift_of_saturated D H φ N N s s' b
  exact ⟨q, j, q0, bracket_quadratic_form_le, deriv_eq_sub_base_value, derivation_coordinate_eq_sum, fun M w f F => tensor_valuation_bound _ _ w f (dvd_mul_right 3 M) (t M) (polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd F (dvd_mul_left _ _)), coordinate_ratio_bound⟩
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
