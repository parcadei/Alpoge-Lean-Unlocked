import P.ExistsPeriodCoverAndSplitEmbedding_M43026
import P.RingMapCompCompatible_M04049
import P.ExistsPrimitivePolynomialPresentation_M07359
import P.MapAevalInt_M24370
import P.ValEqHomOfMem_M76434
import P.IsFormMap_M66054
import P.FiniteConditionOfProperReduction_M57112
import P.EffectiveFormBoundMono_M55157
import P.EvalWeightedHomogeneousScale_M88196
import P.ValuationExtensionHolds_M80284
import P.MapInjective_M74100
import P.ExistsPlaceAbove_M16520

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  valuation_restriction_2 := valuation_extension_holds
  pow_dvd_of_mem_sup_span := core_valuation_condition_3
  maximal := finite_condition_of_proper_reduction_1
  valued_polynomial_data := valued_ring_property
  prime_power_bound := polynomial_measure_bound_4
  base_hypothesis_5 := field_extension_condition_39
  aeval_unramified_of_derivations_eq_zero := exists_place_above
  field_condition_of_prime_power_bound := valuation_family_criterion_1
  compatibility_hypothesis_5 := base_condition_holds_1
  polynomial_size := meromorphic_continuation_law
  structural_hypothesis_12 := intermediate_field_comparison_3
  rational_place_reduction := number_field_growth_bound

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
