import P.PolynomialAndValuationBounds_M68446
import P.BoundedHeightInterpolation_M57962
import P.ValuationNormMeanOfInterpolation_M86930
import P.ModelLiftingPrinciples_M96774
import P.Core_M11465
import P.Core_M99874
import P.Core_M51600
import P.Core_M40904
import P.Core_M66991
import P.Core_M33817
import P.Core_M55280
import P.Core_M24206
import P.Core_M25251
import P.Core_M27863
import P.Core_M00116

namespace w_arith.IntermediateFieldIndependence_2

theorem auxiliary_polynomial_bounds_pow : ResidueMeasureFamily :=
  ⟨bounded_height_interpolation_1, valuation_norm_mean_of_interpolation_1, fun c a => (TranscendentalPlaceData.done c a).2.2, Local_1.done, SubmoduleSystem.done, FiniteValuationWeights.done,
    fun G _ _ _ => ⟨(TranscendentalPlaceData.done G.has_100 G.valuation_group_data).2.1, (TranscendentalPlaceData.done G.has_100 G.valuation_group_data).1⟩, uniform_ideal_estimate.done, Height.done,
    ValuationIntegralityCriterion.done, WeightedIndependence.done, Pair.done, indexed_field_extension_principle.done⟩

theorem polynomial_and_valuation_bounds : IntegralDerivationHypotheses := auxiliary_polynomial_bounds_pow.polynomial_and_valuation_bounds

open indexed_field_extension_principle in
theorem exists_map_of_projective_relations : FieldPointFunctor.NormalLevelSubgroup :=
  have c := bounded_height_interpolation_1
  have p := polynomial_and_valuation_bounds.pairing
  have a := valuation_polynomial_criterion_3 c
  have e : intermediate_equation_condition := ⟨a, intermediate_field_polynomial_evaluation_holds c a, intermediate_field_polynomial_principle_2 c a (intermediate_field_polynomial_evaluation_holds c a), integral_polynomial_criterion_3 c intermediate_polynomial_condition_holds_2 a⟩
  ⟨c, p, intermediate_polynomial_condition_holds_2, absolute_value_condition_holds c, e, number_field_absolute_value_lemma c, polynomial_extension_condition_holds e, prime_decomposition_condition_holds c valuation_exponent_quotient, finite_group_polynomial_criterion c p, ideal_polynomial_criterion_1 c p,
    integral_polynomial_relation_6 (polynomial_submodule_criterion_1 c intermediate_polynomial_condition_holds_2 e) (number_field_absolute_value_lemma c), integer_polynomial_criterion_1⟩

theorem exists_good_reduction_off_finset : FieldPointFunctor.ring_independence_condition ∧ FieldPointFunctor.intermediate_field_independence_condition_4 ∧ FieldPointFunctor.relative_basis_condition ∧ intermediate_integrality_condition_1 := FieldPointFunctor.done exists_map_of_projective_relations polynomial_and_valuation_bounds.bound

end w_arith.IntermediateFieldIndependence_2
