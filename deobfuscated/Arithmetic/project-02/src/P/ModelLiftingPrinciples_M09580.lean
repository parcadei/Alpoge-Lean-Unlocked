import P.AuxiliaryCompatibility_M67504
import P.OrderedFamilyIsoMap_M16957
import P.JointRelationTransfer_M97153
import P.LaurentEqShiftPowerSeries_M11382
import P.SmallRangeSpecialization_M55778
import P.IntegralIdealCriterion_M26316
import P.LaurentConditionSingle_M38483
import P.CoeffLaurentScalarExtension_M63408
import P.AevalPairMem_M04613
import P.FrobeniusSubstitutionBound_M30013
import P.CardLeOfIndependentMemSpan_M36109
import P.IsDomainOfRegularPrincipalMaximal_M39830
import P.ExistsComputableGrowthExponent_M72378
import P.ExistsEndomorphismEventuallyCongruent_M96677
import P.WittMatrixEstimate_M31832
import P.NumberFieldPolynomialBoundHolds_M59673
import P.DedekindPlaceConditionHolds_M57010
import P.LocalApproximationOfPlaceBounds_M96031
import P.LaurentConditionOfNormalizedGapBasis_M36001
import P.LaurentConditionSingle_M73583
import P.LaurentSeriesConditionPow_M13391
import P.IteratedAlgebraMapEqSingle_M06803
import P.LeadingCoeffMul_M59061
import P.LaurentEqShiftPowerSeries_M23104
import P.CoeffMapLaurent_M10641
import P.LaurentConditionOfNormalizedGapBasis_M54964
import P.ValuationOfReductionAndAtlas_M80701
import P.LaurentEqShiftPowerSeries_M29638
import P.FiniteRangeOfMapMemFinset_M54381
import P.MapMap_M32630
import P.FamilyMemRing_M30934

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  ring_law := integer_ring_condition_5
  submodule_eq_2 := measure_submodule_identity
  root := local_period_chart_of_reduction
  core_identity_2 := auxiliary_compatibility
  move := finite_matrix_submodule_condition
  polynomial_linear_independence := polynomial_independence_condition_3
  relation := arithmetic_condition_holds_2
  pair := pair_condition
  polynomial_identity_eq_1 := polynomial_absolute_value_condition_3
  generate := generation_property
  finite_absolute_value_bound := finite_absolute_value_bound_4
  finite_set_bound_12 := finite_cardinality_condition_7
  multivariate_polynomial_condition_82 := multivariate_auxiliary_condition
  exists_lift_of_jacobian_ne_zero := ideal_absolute_value_condition
  eq_of_coefficient_map_eq := valuation_of_reduction_and_atlas
  normalForm := bounded_integral_polynomial_data
  finite_integer_condition_3 := finite_integer_condition_1
  parabolic_factorization_criterion := polynomial_auxiliary_relation
  minimal_polynomial_condition := number_field_polynomial_bound_holds_1
  finset_ring_eq := multivariate_polynomial_criterion_46
  extensions := valuation_ideal_condition_5
  model := dedekind_place_condition_holds_1
  exists_center_of_affine_open := valuative_ideal_criterion
  filtered_independent_frame := differential_subfield_criterion_1
  exists_integral_tuple_of_valuation_bounds := integral_matrix_ideal_condition
  finset_integral_spec := finite_integrality_condition
  valuation_polynomial_spec := search_approximation_of_effective_form
  integral_ideal_eq := integral_ideal_criterion
  natural_bound_2 := polynomial_reduction_principle
  natural_index_condition_1 := height_one_prime_condition_7
  ring_identity := submodule_dimension_condition

theorem eli_100 : CoreHypotheses := model_lifting_principles_1.top

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
