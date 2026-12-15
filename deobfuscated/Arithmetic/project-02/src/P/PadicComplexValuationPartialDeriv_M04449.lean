import P.ModelLiftingPrinciples_M78609
import P.IdealMultiplicityLe_M33843

namespace w_arith.EffectiveForm_1
open ValuedFieldExtensions_5 SmoothCenterResolutionWithNormalizedGap

theorem padic_complex_valuation_partial_deriv : ReductionAndAtlasHypotheses :=
  ⟨exists_map_of_projective_relations, (IntermediateFieldIndependence_2.Variants_1.done IntermediateFieldIndependence_2.auxiliary_polynomial_bounds_pow).2.2.1, pointwise_stabilizer_1.exists_bihomogeneous_coordinates exists_map_of_projective_relations, valued_extension_condition.absolute_value_extension_laws, ring_expr_equivariant_radial_contraction, equivariant_radial_contraction_holds⟩

theorem ModelLiftingPrinciples.polynomial_and_dedekind_conditions_of_lifting (h : ModelLiftingPrinciples) (t : GrowthDualityHypotheses) (k : Scheme.Ari_101) (w : SmoothCurve_1.curve_base_change_condition)
    (s : EquivariantVectorCovectorFamily.intermediate_field_valuation_extension_condition_3) (f : finite_support_and_local_vanishing) (v : respects_degree_bound.padic_complex_valuation_condition) (p : quadratic_presentation_height_bound) (G : ℕ → ℕ) (c : Computable G) (r : theta_coordinate_bound G) :
    residue_model_polynomial_vector_condition ∧ computable_curve_residue_degree_bounds ∧ computable_log_norm_sum_bound :=
  have d := h.valuation_estimate_of_local_coordinates padic_complex_valuation_partial_deriv (h.field_ring_property_of_local_comparison t padic_complex_valuation_partial_deriv (ValuativeSubspaces.dedekind_arithmetic_condition.done exists_map_of_projective_relations.valuation_group_data exists_map_of_projective_relations.has_100 exists_map_of_projective_relations.transcendental_place_valuation))
    (Loc.growth_duality_hypotheses_of_size_bounds exists_map_of_projective_relations (discriminant_error_bound.done exists_map_of_projective_relations) padic_complex_valuation_partial_deriv.val) (finite_of_valuation_degree_bound v)
  h.polynomial_and_ideal_conditions (valuation_growth_of_auxiliary_bounds k w) equivariant_radial_contraction_holds s f p (h.number_field_computation G c r) d.1 d.2

end w_arith.EffectiveForm_1
