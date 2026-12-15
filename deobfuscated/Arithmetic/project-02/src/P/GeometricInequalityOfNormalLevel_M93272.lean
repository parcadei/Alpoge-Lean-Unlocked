import P.ValuationSpecialization_M65864
import P.ExistsLocalSectionRefinement_M92590
import P.Points_M91118
import P.PrimeSpecializationOfUniformizer_M96390
import P.DerivationMemIntermediateField_M82960
import P.ValuationSubringNeTop_M53579
import P.Tangent_M35133
import P.DedekindFieldConditionHolds_M09655
import P.ExistsChartForParameterFiber_M55584
import P.ExistsCountableCompatibleExtension_M49989
import P.NumberFieldValuationCondition_M59426
import P.IntegerIntegralEstimate_M60042
import P.WeightedPlaceConditionHolds_M27818

namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1

theorem scheme_valuation_of_normal_level (k : NormalLevelSubgroup) : ideal_factorization_condition_18 := weighted_place_condition_holds k normalized_place_condition_holds dedekind_field_condition_holds_16

theorem geometric_inequality_of_normal_level (k : NormalLevelSubgroup) : geometric_inequality_condition :=
  core_condition_holds_5 k.integral_factor_of_commuting_transform (scheme_integrality_property k) (integer_integral_estimate k.integral_factor_of_commuting_transform (scheme_integrality_property k)) normalized_place_condition_holds (valuation_of_dedekind_domain k) dedekind_field_condition_holds_16


theorem height_one_bound_of_normal_level (k : NormalLevelSubgroup) : norm_comparison_condition_1 :=
  integer_integrality_condition_1 k (scheme_integrality_property k) (polynomial_property_of_valuation k (scheme_integrality_property k)) (geometric_inequality_of_normal_level k) (valuation_condition_of_matrix k.integral_factor_of_commuting_transform (scheme_integrality_property k) (geometric_inequality_of_normal_level k))

theorem dedekind_arithmetic_of_normal_level (k : NormalLevelSubgroup) : valuation_patch_fiber_lower_bound := integrality_of_discrete_valuation k (scheme_integrality_property k) (polynomial_property_of_valuation k (scheme_integrality_property k)) (geometric_inequality_of_normal_level k)
  (valuation_condition_of_matrix k.integral_factor_of_commuting_transform (scheme_integrality_property k) (geometric_inequality_of_normal_level k)) (function_field_valuation k) (scheme_valuation_of_normal_level k) (height_one_bound_of_normal_level k)

theorem ideal_bound_of_normal_level (k : NormalLevelSubgroup) : arithmetic_degree_condition_7 := number_field_valuation_condition_176 (geometric_inequality_of_normal_level k) (dedekind_arithmetic_of_normal_level k)
  (valuation_property_of_dedekind k.integral_factor_of_commuting_transform (scheme_integrality_property k) (integer_integral_estimate k.integral_factor_of_commuting_transform (scheme_integrality_property k)) (function_field_valuation k))

theorem dedekind_condition_of_normal_level (k : NormalLevelSubgroup) : bmy_bound_of_dedekind_height := dedekind_condition_of_height_one (log_bound_of_normal_level k) (dedekind_bound_of_normal_level k) (dedekind_arithmetic_of_normal_level k) (ideal_bound_of_normal_level k)

theorem normal_level_dedekind (k : NormalLevelSubgroup) : dedekind_arithmetic_condition_44 := dedekind_reduction_of_height_one (dedekind_condition_of_normal_level k) (dedekind_arithmetic_of_normal_level k)

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
