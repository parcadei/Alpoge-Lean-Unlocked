module
public import P.DedekindIntegralityCondition_M09629
public import P.NumberFieldPolynomialGrowth_M32430

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

def intermediate_field_bound_6 : Prop :=
  iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → ded_100 → weighted_filtration_polynomial_system_condition → pade_approximation_of_vanishing_hankel_dets →
  exponent_growth_condition genus_bound_1 → LocalHeightEstimates → projective_family_specialization_obstruction → genus_preservation_under_specialization → specialized_function_field_model_transfer → dedekind_extension_property → absolute_value_valuation_compatibility_5 →
  reduced_period_basis_and_differential_laws → valuation_absolute_value_comparison_1 → valuation_comparison_condition_5 → partial_derivation_extension → invariant_set_absolute_valuation_condition → field_of_definition_condition_1 → ideal_norm_condition_7 →
  power_series_congruence_witness_spec → field_polynomial_specialization → valuation_normalization_3 → absolute_value_valuation_compatibility_13 → absolute_height_condition_2 → bombieri_lang_height_hypothesis.absolute_value_bound_condition_2 →
  multivariate_reduction_condition → ring_condition_of_matrix → finite_ring_bound_lifting → theta_polynomial_lifting → relative_basis_condition_1 → relative_degree_bound_condition →
  relative_height_bound_condition → theta_field_bound → number_field_polynomial_condition_21 → bound_of_lift → relative_extension_condition → relative_norm_condition →
  relative_trace_condition_2 → intermediate_field_condition_4 → arithmetic_polynomial_bound_condition → arithmetic_specialization_condition → relative_discriminant_condition → relative_integrality_condition →
  extension_of_number_fields_condition → relative_generator_condition → log_bound_of_integrality → relative_embedding_condition → logarithmic_bound_lifting → growth_condition_of_dedekind_bounds →
  relative_dimension_condition_1 → integral_height_condition_2

end Corollaries_1.Curves_1
