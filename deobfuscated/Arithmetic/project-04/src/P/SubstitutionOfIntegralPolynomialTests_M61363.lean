import P.ExistsNormalizedGenericPoint_M13018

namespace w_arith.Hyperbolic_1

def initial_hypothesis : Prop := matrix_analyticity_hypothesis → analytic_derivative_condition_16

def comparison_hypothesis_7 : Prop := analytic_derivative_condition_16 → analytic_function_regularity

def differential_condition_of_matrix_regularity : Prop := matrix_analyticity_hypothesis → analytic_map_regularity → analytic_differential_condition_9

def local_hypothesis : Prop := matrix_analyticity_hypothesis → analytic_differential_condition_18

def lifted_complexity_bound : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → analytic_function_regularity → valuation_error_control

def measure_bound_of_analytic_estimates_1 : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → analytic_function_regularity → analytic_derivative_bound_5

def analytic_differential_of_matrix_and_derivative : Prop := matrix_analyticity_hypothesis → analytic_derivative_condition_19 → analytic_map_differential_condition

def reduction_hypothesis_4 : Prop := analytic_map_measure_condition → analytic_function_regularity → differential_data_analytic_condition

def global_hypothesis : Prop := matrix_analyticity_hypothesis → analytic_map_differential_condition → differential_data_analytic_condition → analytic_extension_property_2

def uniqueness_hypothesis : Prop := matrix_analyticity_hypothesis → analytic_extension_property_2 → analytic_regularity_condition_5

def compatibility_hypothesis_3 : Prop := matrix_analyticity_hypothesis → analytic_map_measure_condition → analytic_function_regularity → analytic_regularity_condition_5 → analytic_rank_condition_2

def analytic_rank_of_matrix_and_differential : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → analytic_rank_property

def structural_condition_12 : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates

def ambient_condition : Prop := matrix_analyticity_hypothesis → analytic_map_measure_condition → analytic_derivative_condition_16 → PrimeFamilyEstimates → analytic_rank_condition_2 → analytic_rank_property → analytic_derivation_condition

def analytic_local_property_of_derivative_bounds : Prop := matrix_analyticity_hypothesis → analytic_map_measure_condition → analytic_derivative_condition_16 → analytic_function_regularity → analytic_differential_condition_9 → analytic_differential_condition_18 →
    valuation_error_control → analytic_derivative_bound_5 → analytic_derivation_condition → analytic_space_differential_condition → analytic_local_property

def differential_measure_of_analytic_matrix : Prop := matrix_analyticity_hypothesis → differential_measure_condition_7

def extension_hypothesis_2 : Prop := matrix_analyticity_hypothesis → analytic_map_measure_condition → analytic_derivative_condition_16 → analytic_rank_condition_2 → BoxMeasureSpace → differential_measure_condition_7 →
    differential_measure_condition_2

def polynomial_bound_of_box_measure : Prop := analytic_map_measure_condition → BoxMeasureSpace → differential_measure_predicate

def restriction_condition : Prop := analytic_differential_condition_18 → analytic_local_property → analytic_regularity_condition_6 → BoxMeasureSpace → differential_measure_condition_2 → differential_measure_bound_1

def auxiliary_existence_condition : Prop := analytic_map_measure_condition → BoxMeasureSpace → analytic_measure_condition

def auxiliary_hypothesis_1 : Prop := differential_measure_bound_1 → analytic_measure_condition → differential_measure_predicate → differential_measure_condition_8

def analytic_derivative_bound_condition : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_section_differentiability_condition → local_section_derivative_bound

def polynomial_elimination_auxiliary_condition : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses

def analytic_extension_of_differential_exactness : Prop := PrimeFamilyEstimates → DifferentialExactnessHypotheses → curve_bound_dilation_estimate

def finiteness_hypothesis : Prop := analytic_section_differentiability_condition → analytic_derivative_condition_93 → analytic_extension_condition → local_section_analytic_differential_condition

def finite_reduction_condition : Prop := analytic_map_measure_condition → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → analytic_differential_condition_4 → curve_bound_dilation_estimate → local_section_analytic_differential_condition
    → bounded_analytic_curve_approximation

def polynomial_relation_principle : Prop := PrimeFamilyEstimates → analytic_differential_condition_4 → curve_bound_dilation_estimate → Regular_1

def specialization_principle_2 : Prop := analytic_differential_hypothesis_1 → analytic_section_differentiability_condition → analytic_derivative_condition_14 → local_section_analytic_derivative_condition_1

def polynomial_elimination_auxiliary_hypothesis : Prop := PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → bombieri_lang_height_condition_3

def substitution_of_integral_polynomial_tests : Prop := PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → The_100

def stability_condition_1 : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_derivative_condition_65

def existence_hypothesis_1 : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → analytic_differential_condition_16 → The_100 → analytic_derivative_condition_65
    → unit_ball_integral_sum_bound

def analytic_local_section_of_differentiability : Prop := analytic_section_differentiability_condition → AnalyticLocalSection

def structural_hypothesis : Prop := analytic_section_differentiability_condition → AnalyticLocalSection → local_section_analytic_derivative_condition

def polynomial_elimination_base_hypothesis : Prop := analytic_differential_hypothesis_1 → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → AnalyticLocalSection → circle_average_variation_bound

def uniform_comparison_condition_1 : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → PrimeFamilyEstimates → analytic_derivative_condition_14 → complex_differentiability_condition

def lifting_principle : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → local_section_analytic_derivative_condition_1 → unit_ball_integral_sum_bound →
    local_section_analytic_derivative_condition → circle_average_variation_bound → analytic_derivative_condition_38 → complex_differentiability_condition → analytic_parametrization_condition

def auxiliary_condition_20 : Prop := PrimeFamilyEstimates → curve_bound_dilation_estimate → local_section_analytic_differential_condition → bounded_analytic_curve_approximation → Regular_1 → analytic_parametrization_condition → analytic_pointwise_lower_bound

def realization_condition : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_section_differentiability_condition → generic_point_bombieri_lang_height_bound

def approximation_condition_2 : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → bombieri_lang_height_condition_3 → generic_point_bombieri_lang_height_bound → exists_common_minorant_with_error

def comparison_principle_2 : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → bombieri_lang_height_condition_3 → exists_common_minorant_with_error → bombieri_lang_height_condition_10

def bombieri_lang_height_of_differential_data : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_section_differentiability_condition → DifferentialExactnessHypotheses → bombieri_lang_height_condition_3 → bombieri_lang_height_condition_10 → bombieri_lang_height_hypothesis →
    local_analytic_weight_condition

def uniformity_hypothesis_1 : Prop := matrix_analyticity_hypothesis → analytic_map_measure_condition → PrimeFamilyEstimates → analytic_derivative_condition_14 → Brody_1

def projective_chain_condition : Prop := PrimeFamilyEstimates → Brody_1 → local_height_control

def basic_condition : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → PrimeFamilyEstimates → analytic_section_differentiability_condition → integer_parameter_of_product_ne_zero

def uniform_height_of_differential_bounds : Prop := analytic_map_measure_condition → PrimeFamilyEstimates → BoxMeasureSpace → local_section_derivative_bound → bombieri_lang_height_condition_3 → analytic_pointwise_lower_bound →
    local_analytic_weight_condition → exists_regular_weight_log_bound

end w_arith.Hyperbolic_1
