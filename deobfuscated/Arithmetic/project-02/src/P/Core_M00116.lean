import P.PolynomialAndValuationBounds_M68446
import P.FieldBoundOfValuationNormMean_M19722
import P.ExistsSurjectiveWittLift_M23918
import P.AnalyticCoordinatesOfDenominatorNeZero_M71971
import P.ReductionOfValuationHypotheses_M44282

namespace w_arith.IntermediateFieldIndependence_2.Variants_1

theorem done (h : ResidueMeasureFamily) : finsupp_field_condition ∧ valuation_mean_condition ∧ finite_support_field_condition ∧ ValuationNormMeanHypotheses ∧ DifferentialExactness :=
  have c := h.has_100
  have a := h.valuation_group_data c
  have G : Ground_1 := ⟨c, a, h.valuation_submodule_condition c a⟩
  have K := h.loc G
  have W := (h.filtered_piece_le_homogeneous_image G K).1
  have m := (h.gauss_factorization_and_valuation G K W).1
  have r := h.polynomial_and_valuation_bounds
  ⟨field_bound_of_valuation_norm_mean a, field_condition_of_presentation (field_bound_of_valuation_norm_mean a) r.der_100 r.connected,
    finsupp_condition_of_reduction c a m W.filtered_piece_le_homogeneous_image W.field_module_condition r.reindex_witness_function r.der_100 r.intermediate_valuation_condition_26 (presentation_finsupp_variant c m W.filtered_piece_le_homogeneous_image W.field_module_condition r.connected)
      (reduction_of_valuation_hypotheses G K (h.nodal G K W m).2), a, W.filtered_piece_le_homogeneous_image⟩

end w_arith.IntermediateFieldIndependence_2.Variants_1
