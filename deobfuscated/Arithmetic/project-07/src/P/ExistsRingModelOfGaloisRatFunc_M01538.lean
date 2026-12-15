module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.ResidueCongrMul_M89653
public import P.DerivationEqMulOfTranscendental_M17683
public import P.ExistsValuationSubringNonunits_M18231
public import P.ExistsValuationParameter_M55220
public import P.RankPreservingEvaluationBound_M21616
public import P.TranscendenceDegreeEqOne_M41288
public import P.FgTopOfFiniteExtension_M60066

@[expose] public section

namespace Corollaries_1.Curves_1

theorem exists_ring_model_of_galois_rat_func : SeparatingFormFamily := by
  intro k K _ _ _ _ D t hK hD A _ s hs
  exact w_arith.tower_pairing_criterion.valuation_extension_10
    (w_arith.tower_pairing_criterion.valuation_restriction_4 w_arith.tower_pairing_criterion.different_ideal_condition_holds_1 w_arith.tower_pairing_criterion.uniformizer_derivative_integral_holds
      w_arith.tower_pairing_criterion.different_ideal_condition_3 w_arith.tower_pairing_criterion.intermediate_field_integer_property)
    w_arith.tower_pairing_criterion.reciprocal_relation k K hK D t hD A s hs

end Corollaries_1.Curves_1
