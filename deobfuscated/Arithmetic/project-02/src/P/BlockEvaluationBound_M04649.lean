import P.EquivariantRadialContraction_M76444

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open IntermediateFieldIndependence_2

theorem block_evaluation_bound (h1 : absolute_value_compatibility_10) (h2 : absolute_valuation_bound) (h3 : absolute_value_extension_condition_2) (h4 : multivariate_polynomial_condition_11) (h5 : intermediate_abs_bound) (abv_100 : valuation_equivalence_condition_2)
    (h7 : intermediate_abs_comparison) (h_loc_9582 : intermediate_abs_condition) (h_loc_102 : intermediate_field_bounds_of_pullback_and_span) (hlo_156 : absolute_value_restriction_condition_1) (h_loc_5274 : absolute_value_comparison_condition_18) (h12 : integral_extension_condition_60)
    (h13 : intermediate_field_polynomial_condition_21) (h_le_3817 : admissibility_hypothesis) (h_lt_190 : valuation_norm_compatibility) (h_lt_382 : zeta_condition_of_matrix_continuity) (h_loc_7572 : valuation_norm_bound) (h_le_5742 : valuation_normalization_condition_4)
    (h_loc_4145 : polynomial_equation_condition) (h_le_6587 : absolute_value_domination_condition) (h21 : index_block_hypothesis) (h_loc_5346 : valuation_continuity_condition_2) (h23 : mv_polynomial_restriction) :
    ValuationNormMeanHypotheses → TranscendentalPlaceData.bounded_valuation_restriction_condition → Val.EquivariantRadialContraction → valued_extension_condition.AbsoluteValueExtensionLaws → ValuativeSubspaces.Dual → EquivariantRadialContraction := fun a e v p d =>
  have exists_interpolating_coordinates : ObservableFiltrationHypotheses := h1
  have h_loc_9958 : square_corner_absolute_value_condition := h2 exists_interpolating_coordinates
  have h_loc_17289 : weighted_matrix_valuation_duality := h3 exists_interpolating_coordinates
  have h_loc_10679 : Span := h4 exists_interpolating_coordinates
  have h_loc_15445 : PolynomialPullbackAxioms := h5
  have h_loc_3188 : radial_contraction_valuation_extension_condition := abv_100
  have h_loc_4396 : RationalSpanRules := h7 h_loc_3188
  have h_loc_362 : PolynomialBoundPullback := h_loc_9582 h_loc_3188 h_loc_4396
  have h_loc_12585 : projective_image_intermediate_field_condition := h_loc_102 h_loc_15445 h_loc_4396
  have h_loc_10625 : valuation_norm_comparison := hlo_156 e v.scaled_ball_mean_le_integral v.poly
  have h_loc_18005 : valuation_norm_extension := h_loc_5274
  have h_loc_4513 : Integral := h12 h_loc_10625 h_loc_18005
  have bound' : derivation_scalar_integrality := h13
  have compare' : operator_matrix_transport_and_adjoint := h_le_3817 h_loc_3188 h_loc_4513 bound'
  have h_loc_17656 : Algebraic_1 := h_lt_190
  have h_loc_16398 : number_field_zeta_condition := h_lt_382 p h_loc_3188 compare'
  have h_loc_10081 : absolute_valuation_compatibility_2 := h_loc_7572 p h_loc_17656 h_loc_16398
  have h_loc_14773 : exists_valued_linear_form_bounds := h_le_5742 a h_loc_3188
  have sections' : affine_chart_data := h_loc_4145 a d h_loc_3188 h_loc_14773
  have h_loc_9265 : absolute_valuation_condition_2 := h_le_6587 p
  have place_vanishing_implication : HeightTransfer_1 := h21 a h_loc_16398 h_loc_14773 sections' h_loc_9265
  have h_loc_9082 : absolute_value_and_valuation_condition := h_loc_5346 p
  have h_loc_3509 : chart_good_locus := h23 p h_loc_3188 h_loc_10081 h_loc_9082
  ⟨exists_interpolating_coordinates, h_loc_9958, h_loc_17289, h_loc_10679, h_loc_15445, h_loc_4396, h_loc_362, h_loc_12585, h_loc_10081, h_loc_14773, h_loc_9265, place_vanishing_implication, h_loc_3509⟩

end w_arith.ValuedFieldExtensions_5.RingExpr
