module
public import P.AffineRatioCover_M31523
public import P.DerivationRankConditions_M67838
public import P.DualNumberValuationCondition_M86713

@[expose] public section

namespace w_arith.V.number_field_polynomial_2
open w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality

structure WittHomogeneityHypotheses : Prop where
  exists_finsupp_finite_place_exponents : is_surjective_mod_prime.AbsoluteValueExtensionLaws
  short : small_dual_vector_or_bounded_matrix
  bracket : absolute_value_independence_condition
  presentation_relation : absolute_value_linear_condition
  projection_mul_transport_absorb : number_field_arithmetic_condition_7
  ext : FieldExtensionData.absolute_value_valuation_condition_1
  closure : bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure
  lift : section_frame_intermediate_field_condition
  cut : subfield_descent_condition
  power_growth_bound : CoprimeSumHypotheses.siegel_generator_iteration_bounds
  parameters : ∀ a, CoprimeSumHypotheses.valuation_extension_polynomial_estimate a (CoprimeSumHypotheses.power_growth_bound a)^[81]
  factor : ∀ a, CoprimeSumHypotheses.valuation_extension_integrality_condition a (CoprimeSumHypotheses.power_growth_bound a)^[81]
  witt_transform_of_linear_independent : One.arithmetic_polynomial_condition_107

structure PrimeMatrixCriteria : Prop where
  absolute_value_independence_holds : graded_expansion_absolute_value_independence
  valuation_comparison_hypothesis_holds : valuation_comparison_hypothesis
  absolute_value_independence_of_extension_laws : independent_family_bound
  independence_lower_bound_of_extension_laws : independence_lower_bound
  absolute_value_prime_condition : linear_combination_bound
  prime_absolute_value_condition_holds_1 : prime_absolute_value_condition_15
  prime_absolute_value_criterion : linear_form_abs_bound
  prime_finset_of_finsupp : padic_valuation_exceptional_prime_bound

structure PolynomialIntegralityCriteria : Prop where
  integral_absolute_value_bound_holds : integral_absolute_value_bound_1
  integral_extension_property : integral_abs_value_condition
  integral_absolute_value_property : integral_absolute_value_condition_6
  integral_absolute_value_of_polynomial : absolute_value_integrality_condition_3
  integral_norm_bound_holds : integral_norm_bound
  polynomial_jet_space_of_integrality_conditions : integral_span_lift
  absolute_integrability_condition_holds : absolute_integrability_condition
  integral_abs_bound_of_polynomial_relation : integral_absolute_value_bound
  integral_abs_bound_holds : integral_abs_bound_1
  number_field_intermediate_result : section_frame_number_field_adjoin_condition
  polynomial_field_algebra : integral_absolute_value_condition_4
  specialization_condition_holds : specialization_condition_2

structure CongruenceMinorBounds : Prop where
  absolute_valuation_condition_holds_1 : square_corner_absolute_valuation_condition
  exists_small_valuation_derivative : small_valuation_derivation_condition
  integral_polynomial_valuation : resultant_valuation_bound_1
  absolute_value_of_finite_valuations : resultant_absolute_value_bound
  finite_family_of_linear_independence : dual_number_valuation_condition_1
  finite_type_finset_property : small_hitting_set_of_half_density
  polynomial_valuation_of_finite_family : polynomial_valuation_condition_11
  finite_index_finset_property : valued_polynomial_criterion_1
  finite_place_tuple_weight : dual_number_valuation_condition
  leadingTerm : joint_modular_model_polynomial_relation
  polynomial_family_property : exponent_polynomial_factor_map_and_height
  valuation_polynomial_of_dual_number_criteria : polynomial_valuation_condition_61
  valuation_tower_condition_holds : valuation_tower_condition_14
  eq_zero_of_eval_eq_zero_of_derivations : eval_eq_zero_imp_zero_of_derivations
  absolute_value_valuation_of_polynomial : resultant_valuation_comparison
  valuation_mvpoly_data : resultant_specialization_bound
  prime_weight : resultant_valuation_condition_1
  absolute_value_valuation_property_2 : valuation_absolute_value_property

structure PrimeIndependenceCriteria : Prop where
  indexed_integer_matrix : prime_independence_condition_1
  linear_independence_at_prime_2 : affine_ratio_cover_of_prime_independence
  prime_independence_criterion : prime_linear_independence_of_integrality
  prime_family_independence : prime_linear_relation_of_affine_ratio_cover
  prime_linear_independence_9 : prime_span_of_absolute_value_independence
  prime_independence_bound : prime_dimension_condition
  prime_independence_relation : prime_generation_condition
  prime_independence_specialization : prime_independence_criterion_1
  prime_independence_reduction : prime_linear_independence_condition_3
  prime_independence_condition_holds_1 : linear_independence_of_prime_coefficients

structure SubmoduleNormCriteria : Prop where
  finite_submodule_property_2 : is_prime_absolute_value
  polynomial_of_matrix_independence : finite_span_reduction
  prime_norm_property : prime_independence_of_absolute_value_independence
  prime_abs_value_condition_holds : prime_abs_value_condition_2
  linear_independence_at_prime_1 : prime_linear_independence_condition_1
  independence_mod_prime_1 : is_independent_mod_prime
  natural_parameter_property : matrix_independence_hypothesis
  polynomial_reduction_condition_holds_3 : mv_polynomial_reduction_condition_1
  linear_independence_matrix_criterion : matrix_column_independence_condition
  matrix_independence_of_submodule : short_vector_matrix_rank_condition

structure GrowthDualityHypotheses : Prop where
  ball : graded_expansion_absolute_value_independence
  etale : polynomial_eval_size_bound
  sized : absolute_value_integrality_condition_1
  reg : absolute_value_integral_condition
  linear : polynomial_family_hypothesis_2
  dependent : pol_104
  exists_local_hypersurface_presentation : exists_bounded_relation_with_nat_leading_coeff
  bound : integral_element_absolute_value_bound
  above : absolute_value_integrality_condition_2
  adjoin : arithmetic_polynomial_condition
  extension : integral_absolute_value_condition_4
  lift : exists_independent_minor_and_residue_lifts
  mult : matrix_independence_hypothesis
  basis : independent_lattice_frame_bound

theorem valuation_criterion_of_polynomial_bounds_1 (k : WittHomogeneityHypotheses) (l : PrimeMatrixCriteria) (g : PolynomialIntegralityCriteria) (s : CongruenceMinorBounds) (o : PrimeIndependenceCriteria)
    (c : SubmoduleNormCriteria) : GrowthDualityHypotheses :=
  have local_exponent_sum_sub_correction := l.absolute_value_independence_of_extension_laws k.exists_finsupp_finite_place_exponents
  have add := l.independence_lower_bound_of_extension_laws k.exists_finsupp_finite_place_exponents l.absolute_value_independence_holds
  have dichotomy := l.prime_absolute_value_condition_holds_1 k.exists_finsupp_finite_place_exponents k.short l.absolute_value_independence_holds l.valuation_comparison_hypothesis_holds
  have etale := g.integral_absolute_value_bound_holds k.power_growth_bound k.parameters
  have sized := g.integral_extension_property k.projection_mul_transport_absorb k.ext etale
  have reg := g.integral_absolute_value_property k.ext sized
  have linear := g.integral_absolute_value_of_polynomial reg
  have dual := g.integral_norm_bound_holds reg linear
  have dependent := g.polynomial_jet_space_of_integrality_conditions k.projection_mul_transport_absorb sized reg
  have exists_local_hypersurface_presentation := g.absolute_integrability_condition_holds k.power_growth_bound k.factor sized
  have above := g.integral_abs_bound_holds k.lift k.projection_mul_transport_absorb k.ext etale
  have adjoin := g.number_field_intermediate_result k.cut reg above
  have gate := g.specialization_condition_holds k.witt_transform_of_linear_independent local_exponent_sum_sub_correction reg linear dependent
  have roots := s.valuation_tower_condition_holds s.absolute_valuation_condition_holds_1 s.exists_small_valuation_derivative s.polynomial_family_property (s.valuation_polynomial_of_dual_number_criteria s.absolute_valuation_condition_holds_1
    (s.integral_polynomial_valuation s.absolute_valuation_condition_holds_1) (s.polynomial_valuation_of_finite_family s.finite_family_of_linear_independence s.finite_type_finset_property) s.finite_index_finset_property s.finite_place_tuple_weight
    s.leadingTerm) (s.absolute_value_of_finite_valuations s.absolute_valuation_condition_holds_1 s.exists_small_valuation_derivative)
  have lift := s.absolute_value_valuation_property_2 k.closure l.valuation_comparison_hypothesis_holds reg linear dual (g.integral_abs_bound_of_polynomial_relation exists_local_hypersurface_presentation) (s.valuation_mvpoly_data
    s.eq_zero_of_eval_eq_zero_of_derivations roots (s.absolute_value_valuation_of_polynomial s.absolute_valuation_condition_holds_1 roots)) s.prime_weight
  have iterates := o.prime_independence_criterion reg linear
  have h_loc_619 := o.prime_independence_condition_holds_1 l.valuation_comparison_hypothesis_holds reg linear dual (o.prime_independence_reduction dichotomy reg iterates
    (o.prime_family_independence reg linear (o.linear_independence_at_prime_2 k.exists_finsupp_finite_place_exponents l.valuation_comparison_hypothesis_holds o.indexed_integer_matrix) iterates)
    (o.prime_independence_relation (o.prime_linear_independence_9 k.exists_finsupp_finite_place_exponents l.absolute_value_independence_holds) (o.prime_independence_bound k.exists_finsupp_finite_place_exponents))
    (o.prime_independence_specialization reg linear iterates))
  have is_cartan_of_double_bracket := c.independence_mod_prime_1 k.exists_finsupp_finite_place_exponents l.absolute_value_independence_holds l.valuation_comparison_hypothesis_holds local_exponent_sum_sub_correction add (l.prime_absolute_value_criterion k.exists_finsupp_finite_place_exponents l.absolute_value_independence_holds)
    l.prime_finset_of_finsupp reg linear g.polynomial_field_algebra adjoin gate dual (c.finite_submodule_property_2 reg g.polynomial_field_algebra)
    (c.polynomial_of_matrix_independence k.bracket k.presentation_relation reg linear) (c.prime_abs_value_condition_holds k.bracket k.exists_finsupp_finite_place_exponents add
      (l.absolute_value_prime_condition k.exists_finsupp_finite_place_exponents) reg linear (c.prime_norm_property k.exists_finsupp_finite_place_exponents l.absolute_value_independence_holds)) (c.linear_independence_at_prime_1 reg dual)
  ⟨l.absolute_value_independence_holds, etale, sized, reg, linear, dependent, exists_local_hypersurface_presentation, g.integral_abs_bound_of_polynomial_relation exists_local_hypersurface_presentation, above, adjoin, g.polynomial_field_algebra,
    lift, c.natural_parameter_property, c.matrix_independence_of_submodule local_exponent_sum_sub_correction dichotomy reg c.natural_parameter_property is_cartan_of_double_bracket (c.linear_independence_matrix_criterion local_exponent_sum_sub_correction reg c.natural_parameter_property h_loc_619
      (c.polynomial_reduction_condition_holds_3 k.exists_finsupp_finite_place_exponents l.absolute_value_independence_holds reg linear dual s.eq_zero_of_eval_eq_zero_of_derivations c.natural_parameter_property lift gate) is_cartan_of_double_bracket)⟩

end w_arith.V.number_field_polynomial_2
