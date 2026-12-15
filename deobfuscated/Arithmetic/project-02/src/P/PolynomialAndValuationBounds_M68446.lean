import P.DisjointAverageNormDistBounds_M26994

namespace w_arith.IntermediateFieldIndependence_2

structure ResidueMeasureFamily : Prop where
  has_100 : Bou_101
  valuation_group_data : Bou_101 → ValuationNormMeanHypotheses
  valuation_submodule_condition : Bou_101 → ValuationNormMeanHypotheses → compatible_valuation_reductions_exist
  loc : Ground_1 → CoordinateFrameHypotheses
  filtered_piece_le_homogeneous_image : Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses ∧ (simultaneous_model_existence_condition → differential_exactness_valuation_condition)
  gauss_factorization_and_valuation : Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses → GaussSumFactorizationData ∧ binary_polynomial_rational_region ∧ (presentation_parameter_condition → simultaneous_model_existence_condition → exists_integral_projective_local_section)
  nodal : Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses → GaussSumFactorizationData → presentation_parameter_condition ∧ simultaneous_model_existence_condition
  trace : Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → DifferentialExactness → intermediate_valuation_condition_4 → differential_exactness_valuation_condition → simultaneous_model_existence_condition → exists_integral_projective_local_section →
    binary_polynomial_value_condition ∧ polynomial_pair_condition_1 ∧ boundary_flag_growth_condition ∧ differential_exactness_valuation_condition_1
  height : Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → DifferentialExactness → differential_exactness_valuation_condition → exists_integral_projective_local_section → differential_exactness_valuation_condition_1 → Positivity_1
  pow_dvd_of_mem_sup_span : Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → binary_polynomial_rational_region → DifferentialExactness → differential_exactness_valuation_condition → binary_polynomial_value_condition → differential_exactness_valuation_condition_1 → Positivity_1 → ApproximateInvariantBounds
  age : Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → presentation_parameter_condition → exists_integral_projective_local_section → DifferentialExactness → differential_exactness_valuation_condition → binary_polynomial_value_condition → boundary_flag_growth_condition →
    polynomial_pair_condition_1 → differential_exactness_valuation_condition_1 → Positivity_1 → ApproximateInvariantBounds → Count_1
  pair : Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → binary_polynomial_value_condition → Positivity_1 → Count_1 → Core
  field : Bou_101 → binary_polynomial_value_condition → (Core → derivation_scalar_integrality) ∧ field_integer_condition ∧ field_integer_hypothesis

structure IntegralDerivationHypotheses : Prop where
  bound : derivation_scalar_integrality
  field_algebra_spec : field_integer_condition
  field_algebra_map_spec : field_integer_hypothesis
  der_100 : exists_integral_projective_local_section
  connected : presentation_parameter_condition
  reindex_witness_function : differential_exactness_valuation_condition
  pairing : binary_polynomial_value_condition
  intermediate_valuation_condition_26 : differential_exactness_valuation_condition_1
  positivity : Positivity_1
  slope : ApproximateInvariantBounds
  filtered_piece_le_homogeneous_image : DifferentialExactness
  field_module_condition : intermediate_valuation_condition_4
  model : GaussSumFactorizationData
  nodal : simultaneous_model_existence_condition

theorem ResidueMeasureFamily.polynomial_and_valuation_bounds (h : ResidueMeasureFamily) : IntegralDerivationHypotheses :=
  have c := h.has_100
  have a := h.valuation_group_data c
  have G : Ground_1 := ⟨c, a, h.valuation_submodule_condition c a⟩
  have K := h.loc G
  have W := (h.filtered_piece_le_homogeneous_image G K).1
  have S := h.gauss_factorization_and_valuation G K W
  have n := h.nodal G K W S.1
  have b := (h.filtered_piece_le_homogeneous_image G K).2 n.2
  have s := S.2.2 n.1 n.2
  have t := h.trace c a S.1 W.filtered_piece_le_homogeneous_image W.field_module_condition b n.2 s
  have p := h.height c a S.1 W.filtered_piece_le_homogeneous_image b s t.2.2.2
  have l := h.pow_dvd_of_mem_sup_span c a S.1 S.2.1 W.filtered_piece_le_homogeneous_image b t.1 t.2.2.2 p
  have f := h.field c t.1
  ⟨f.1 (h.pair c a b t.1 p (h.age c a S.1 n.1 s W.filtered_piece_le_homogeneous_image b t.1 t.2.2.1 t.2.1 t.2.2.2 p l)), f.2.1, f.2.2, s, n.1, b,
    t.1, t.2.2.2, p, l, W.filtered_piece_le_homogeneous_image, W.field_module_condition, S.1, n.2⟩

end w_arith.IntermediateFieldIndependence_2
