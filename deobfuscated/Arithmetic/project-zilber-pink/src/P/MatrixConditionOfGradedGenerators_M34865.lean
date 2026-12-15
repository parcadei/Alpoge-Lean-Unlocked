import P.AuxiliaryHypotheses_M69330
import P.ExistsUniformLocalOscillationBound_M18371
import P.DependentEval_M83090

set_option autoImplicit false
namespace PolynomialMethods.AdjointGeneratingTriple.box_parametrization_principle
variable (H : AuxiliaryHypotheses) {F : ℕ → ℕ} (g : GradedFractionGenerators F)
include H g
theorem matrix_condition_of_graded_generators : analytic_regularity_3 F :=
  PolynomialCharts.matrix_condition_of_graded_generators ⟨H.lv, H.count_le_succ_height_mul_pi, H.lie_compatible_arithmetic_action, H.polynomial_continuity_condition_holds_1, H.bounded_aeval_int, H.it, H.ho, H.exists_integral_commutator_expansion, H.ja, H.pr, H.id, growth_of_uniform_domination H, Pol_101.polynomial_condition_of_analytic_continuity (bounded_polynomial_field_transfer H) H.h2⟩ (intermediate_valuation_at_scale H) g
theorem polynomial_bound_of_analytic_regularity : base_change_compatibility_transfer F := ContinuousPolynomialMaps.polynomial_bound_of_analytic_regularity H.bounded_aeval_int H.exists_integral_commutator_expansion H.pr (analytic_matrix_reduction H) g (matrix_condition_of_graded_generators H g)
theorem all : bounded_field_extension_criterion F → field_extension_bound_of_auxiliary_polynomials F → subfield_valuation_hypothesis_1 F → theta_number_field_differential_condition F → weighted_valuation_extension_condition_2 F → valuation_reduction_principle F → square_corner_polynomial_condition (mem_succ_of_bounded_iteration^[9] F) := number_field_condition_of_iteration H (fun _ => polynomial_bound_of_analytic_regularity H) g
theorem lifted_constraint_subspace : bounded_field_extension_criterion F → field_extension_bound_of_auxiliary_polynomials F → subfield_valuation_hypothesis_1 F → theta_number_field_differential_condition F → weighted_valuation_extension_condition_2 F → valuation_reduction_principle F → intermediate_field_valuation_extension_condition_2 (mem_succ_of_bounded_iteration^[9] (mem_succ_of_bounded_iteration^[9] F)) := exists_char_zero_realization H (fun _ => polynomial_bound_of_analytic_regularity H) g
end PolynomialMethods.AdjointGeneratingTriple.box_parametrization_principle
