import P.SuccessorSubmoduleCondition_M59207
import P.ExistsQuarticDuplicationMatrix_M77071
import P.DifferentialGeneratingSystemSeven_M97746

set_option autoImplicit false
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index J
theorem indexed_polynomial_row_comparison {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (ty : indexed_polynomial_row.linearized_chart_valuation_condition) (el : indexed_polynomial_row.hypersurface_size_condition_1) (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (lie_normalizer_reduction_1 : finite_scale_index.F.lie_normalizer_reduction_2) (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (ul : indexed_polynomial_row.polynomial_differentiation_condition)
    (exists_valuation_comparison_family : indexed_polynomial_row.differential_polynomial_condition_5) (fr : continuous_measure_condition) (g : GradedFractionGenerators F) (differential_generating_system_2 : J.scalar_condition_1 F) (derivation_eq_on_transcendence_basis : differential_and_entire_of_lift F) (ws : X.period_function_space_2 F S) : bounded_degree_rational_coordinate_formula (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) := fun D D' R c c' => by
  obtain ⟨n, l, h⟩ := exists_quartic_duplication_matrix ty el analytic_polynomial_of_matrix_bounds lie_normalizer_reduction_1 weighted_projectors_mul_inverse cn ul exists_valuation_comparison_family fr g differential_generating_system_2 c.padic_complex_valuation_partial_deriv (derivation_eq_on_transcendence_basis D R _ (complex_of_rooted_direction_system c) le_rfl).1 (derivation_eq_on_transcendence_basis D' R _ (complex_of_rooted_direction_system c') le_rfl).1
    fun n R' a b d => (ws D n R' (c.mono ((id_le_prime_power_window g R).trans a)) b d).exists_rational_intertwiner_of_weight_vanishing
  exact ⟨n, l.trans ((transform_relation_coeffs g R 2 99).trans (le_iteration_bound (graded_generators_iterate g) R)), fun j R' a b => (h j _ (g.mono a) (b.trans (id_le_prime_power_window g R'))).up
    (((graded_generators_iterate g).mono (le_iteration_bound g R')).trans (transform_relation_coeffs (graded_generators_iterate g) R' 2 99))⟩
end PolynomialMethods.number_field_polynomial_bound
