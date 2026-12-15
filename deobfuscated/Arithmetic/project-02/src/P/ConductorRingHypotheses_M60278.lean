import P.ModelLiftingPrinciples_M75159
import P.MemIffCoeffEqZeroOfDegreeLt_M01889
import P.RingProperty_M43045
import P.RationalBasisApply_M60703
import P.PrimeFactorsAtChart_M18878
import P.DedekindNumberFieldCondition_M56634
import P.InfinitePlaceApplyLeHouse_M98542
import P.LogAbsNormSpanEqNegSum_M65944
import P.NumberFieldPlaceProperty_M40540
import P.DedekindNumberFieldCondition_M20160
import P.DedekindDomainCriterion_M19120
import P.MemWeightFiltrationMono_M72696
import P.UniversalWittCoeff_M28890
import P.InvariantFamilyCondition_M73475

namespace w_arith.Flat
open w_arith.AllDegreesForm_1

theorem conductor_ring_hypotheses : ConductorRingHypotheses where
  ring := ring_property_1
  scalar_mul_matrix_eq_zero := number_field_ideal_principle_1
  conductor := number_field_bound_condition_holds_1
  abelian_height_galois_bound := arithmetic_polynomial_condition_holds_2
  element := dedekind_number_field_condition_48
  arch := dedekind_integer_condition_1
  place := ideal_field_finiteness_1
  auxiliary_bivariate_family := number_field_place_property_1
  log_estimate_eq := dedekind_number_field_condition_30
  values := dedekind_domain_criterion
  identity := ideal_factorization_condition_30
  disjoint_average_norm_dist_bounds := dedekind_ideal_condition_17
  formula := invariant_family_condition

end w_arith.Flat
