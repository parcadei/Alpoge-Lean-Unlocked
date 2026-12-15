import P.ComapTrivialOrDiscrete_M28064

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
open OppositeUnipotentFactorization

def model_lifting_base_hypothesis : Prop := dedekind_domain_arithmetic_condition_2 → finite_polynomial_family

def extension_hypothesis : Prop := dedekind_domain_arithmetic_condition_2 → integral_polynomial_condition_2

def model_lifting_comparison_hypothesis : Prop := BoundedPolynomialPresentation → dedekind_domain_arithmetic_condition_2 → finite_polynomial_family → integral_polynomial_condition_2 → fixed_parameter_coeff_bound

def finite_log_bound_of_estimate : Prop := is_admissible_height_set → finite_set_log_bound

def finiteness_hypothesis_2 : Prop := BoundedPolynomialPresentation → fixed_parameter_coeff_bound → exists_universal_normalized_gap_model

def boundedness_hypothesis : Prop := BoundedPolynomialPresentation → dedekind_domain_arithmetic_condition_2 → integral_polynomial_family_condition_1

def model_lifting_compatibility_hypothesis : Prop := BoundedPolynomialPresentation → dedekind_domain_arithmetic_condition_2 → integral_polynomial_condition_67

def model_lifting_existence_hypothesis : Prop := CoreHypotheses → finite_polynomial_family → integrally_closed_iff_bounded_decomposition

def singular_chart_condition : Prop := BoundedPolynomialPresentation → bounded_polynomial_denominator_clearing → dedekind_domain_arithmetic_condition_2 → fixed_parameter_coeff_bound → finite_set_log_bound → mv_polynomial_integrality_condition → integral_coefficient_condition_8

def uniformity_hypothesis_2 : Prop := BoundedPolynomialPresentation → bounded_polynomial_denominator_clearing → dedekind_domain_arithmetic_condition_2 → finite_polynomial_family → exists_universal_normalized_gap_model → integrally_closed_iff_bounded_decomposition →
    integral_relation_condition_2

def model_lifting_reduction_hypothesis : Prop := CoreHypotheses → bounded_polynomial_denominator_clearing → dedekind_domain_arithmetic_condition_2 → exists_universal_normalized_gap_model → integral_polynomial_family_condition_1 → integral_polynomial_condition_67 → integral_polynomial_bound_14

def phase_action_mv_polynomial_hypothesis : Prop := CoreHypotheses → integral_coefficient_condition_8 → integral_relation_condition_2 → integral_polynomial_bound_14 → polynomial_system_property

structure ModelLiftingPrinciples : Prop where
  polynomial_compatibility_9 : bounded_polynomial_denominator_clearing
  log_exp_condition : dedekind_domain_arithmetic_condition_2
  compatibility_condition_11 : model_lifting_base_hypothesis
  polynomial_of_log_exp : extension_hypothesis
  base_condition_5 : model_lifting_comparison_hypothesis
  zero : is_admissible_height_set
  triple_place_family_bound_lt_tower : finite_log_bound_of_estimate
  trunc : mv_polynomial_integrality_condition
  auxiliary_condition_33 : finiteness_hypothesis_2
  base_condition_24 : boundedness_hypothesis
  base_condition_16 : model_lifting_compatibility_hypothesis
  auxiliary_condition_4 : model_lifting_existence_hypothesis
  polynomial_of_finite_log_bound : singular_chart_condition
  polynomial_of_integral_data : uniformity_hypothesis_2
  polynomial_of_ring_conditions : model_lifting_reduction_hypothesis
  exists_universal_chart_overlap : phase_action_mv_polynomial_hypothesis

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples)
    (specializes_to_endomorphism_polynomial : BoundedPolynomialPresentation)
    (cells : CoreHypotheses) : polynomial_system_property := by
  have polynomial_compatibility_9 : bounded_polynomial_denominator_clearing := s.polynomial_compatibility_9
  have log_exp_condition : dedekind_domain_arithmetic_condition_2 := s.log_exp_condition
  have compatibility_condition_11 : finite_polynomial_family := s.compatibility_condition_11 log_exp_condition
  have polynomial_of_log_exp : integral_polynomial_condition_2 := s.polynomial_of_log_exp log_exp_condition
  have base_condition_5 : fixed_parameter_coeff_bound := s.base_condition_5
    specializes_to_endomorphism_polynomial log_exp_condition compatibility_condition_11 polynomial_of_log_exp
  have zero : is_admissible_height_set := s.zero
  have triple_place_family_bound_lt_tower : finite_set_log_bound := s.triple_place_family_bound_lt_tower zero
  have trunc : mv_polynomial_integrality_condition := s.trunc
  have auxiliary_condition_33 : exists_universal_normalized_gap_model := s.auxiliary_condition_33 specializes_to_endomorphism_polynomial base_condition_5
  have base_condition_24 : integral_polynomial_family_condition_1 := s.base_condition_24 specializes_to_endomorphism_polynomial log_exp_condition
  have base_condition_16 : integral_polynomial_condition_67 := s.base_condition_16 specializes_to_endomorphism_polynomial log_exp_condition
  have auxiliary_condition_4 : integrally_closed_iff_bounded_decomposition := s.auxiliary_condition_4 cells compatibility_condition_11
  have polynomial_of_finite_log_bound : integral_coefficient_condition_8 := s.polynomial_of_finite_log_bound
    specializes_to_endomorphism_polynomial polynomial_compatibility_9 log_exp_condition base_condition_5 triple_place_family_bound_lt_tower trunc
  have polynomial_of_integral_data : integral_relation_condition_2 := s.polynomial_of_integral_data
    specializes_to_endomorphism_polynomial polynomial_compatibility_9 log_exp_condition compatibility_condition_11 auxiliary_condition_33 auxiliary_condition_4
  have polynomial_of_ring_conditions : integral_polynomial_bound_14 := s.polynomial_of_ring_conditions
    cells polynomial_compatibility_9 log_exp_condition auxiliary_condition_33 base_condition_24 base_condition_16
  have exists_universal_chart_overlap : polynomial_system_property := s.exists_universal_chart_overlap
    cells polynomial_of_finite_log_bound polynomial_of_integral_data polynomial_of_ring_conditions
  exact exists_universal_chart_overlap

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
