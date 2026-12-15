import P.CompactChartDensityGluing_M35625

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1

def base_condition_3 : Prop := Log_1.valuation_subalgebra_condition → valuation_comparison_condition_47
def arithmetic_bound_condition : Prop := differential_spanning_localization_law → valuation_extension_condition_19
def arithmetic_valuation_condition_1 : Prop := dominating_transcendence_basis → prime_absolute_value_condition_4 → valuation_comparison_condition_47 → differential_spanning_localization_law → valuation_extension_condition_19 → valuation_lifting_condition_6 → number_field_valuation_hypothesis_5
def pole_bound_data_of_witt_specialization : Prop := prime_absolute_value_condition_4 → differential_spanning_localization_law → valuation_comparison_condition_21 → PoleBoundData
def polynomial_derivation_rank_condition : Prop := prime_absolute_value_condition_4 → JacobianSystem
def compatibility_condition_24 : Prop := BoxMeasureSpace → continuous_model_condition → localized_torus_realization_condition
def core_evaluation_condition : Prop := continuous_model_condition → localized_torus_realization_condition → valuation_normalization_condition_1
def existence_condition_4 : Prop := bombieri_lang_condition_7 → continuous_model_condition → valuation_compatibility_condition_10
def auxiliary_estimate : Prop := differential_measure_predicate → weighted_frame_bombieri_lang_conjecture → continuous_model_condition → scaled_volume_form_integral_expansion
def auxiliary_condition_3 : Prop := EquivariantRadialContraction → binary_growth_bound_condition → continuous_model_condition → localized_torus_realization_condition → valuation_normalization_condition_1 → valuation_compatibility_condition_10 → scaled_volume_form_integral_expansion →
  exists_clopen_chart_over_subalgebra
def auxiliary_condition_21 : Prop := JacobianSystem → coordinate_closed_embedding_and_range → torus_coordinates_local_homeomorph
def auxiliary_polynomial_data_of_theta_transfer : Prop := EquivariantRadialContraction → quotient_differential_continuity_condition → AuxiliaryPolynomialData
def core_comparison_condition_4 : Prop := polynomial_zero_null_and_complement_preconnected → quotient_differential_continuity_condition → coordinate_closed_embedding_and_range → torus_coordinates_local_homeomorph → valuation_descent_condition_3 → valuation_restriction_condition_75 →
  AuxiliaryPolynomialData → valuation_extension_condition_14
def reduction_hypothesis_3 : Prop := EquivariantRadialContraction → cusp_unit_continuity_and_equivariance → valuation_extension_condition_14 → smooth_atlas_of_local_series_growth → homogeneous_expansion_after_coordinate_mul
def existence_hypothesis : Prop := prime_absolute_value_condition_4 → number_field_valuation_hypothesis_5 → PoleBoundData → ContainsSpecialLinear_1 → projective_direction_relation → exists_clopen_chart_over_subalgebra → AuxiliaryPolynomialData → valuation_extension_condition_14 →
  smooth_atlas_of_local_series_growth → homogeneous_expansion_after_coordinate_mul → exponential_integrability_flag_lifting → Positivity_1 → HomogeneousCoefficientSystem

structure Algebraic_1 : Prop where
  scheme_criterion_1 : Log_1.valuation_subalgebra_condition
  homogeneous_ideal_dependence : dominating_transcendence_basis
  cover : binary_growth_bound_condition
  local_trivialization_of_constant_fibers : BoxMeasureSpace
  bounded : bombieri_lang_condition_7
  finrank_span_aeval_le : differential_measure_predicate
  dominating_valuation_eq_local_ring : weighted_frame_bombieri_lang_conjecture

theorem algebraic_criterion_of_special_linear_inclusion (h : Algebraic_1) (aev_100 : prime_absolute_value_condition_4) (model : base_condition_3) (away : differential_spanning_localization_law)
    (eventually_transfer_to_alg_closed_fields : arithmetic_bound_condition) (intermediate_field_ideal_condition_6 : valuation_lifting_condition_6) (atlas : arithmetic_valuation_condition_1) (two : valuation_comparison_condition_21) (glue : pole_bound_data_of_witt_specialization)
    (presentation : polynomial_derivation_rank_condition) (exi_138 : ContainsSpecialLinear_1) (frame : projective_direction_relation) (points : continuous_model_condition) (cover : compatibility_condition_24)
    (finite_parameter_condition_1 : core_evaluation_condition) (absolute_value_extension_estimate : existence_condition_4) (submodule_descent : auxiliary_estimate) (dense_rational_place_criterion : auxiliary_condition_3)
    (space : coordinate_closed_embedding_and_range) (inverse : auxiliary_condition_21) (finite : valuation_descent_condition_3) (extend : valuation_restriction_condition_75)
    (projection : auxiliary_polynomial_data_of_theta_transfer) (valuation_cover_family : core_comparison_condition_4) (finite_coordinate_condition_14 : smooth_atlas_of_local_series_growth) (form : reduction_hypothesis_3)
    (filtered_piece_le_homogeneous_image : existence_hypothesis) (connected : polynomial_zero_null_and_complement_preconnected) (common : quotient_differential_continuity_condition) (comb : cusp_unit_continuity_and_equivariance)
    (canonical : exponential_integrability_flag_lifting) (exists_bihomogeneous_coordinates : EquivariantRadialContraction) (positive : Positivity_1) : HomogeneousCoefficientSystem :=
  have hc := cover h.local_trivialization_of_constant_fibers points
  have hp := projection exists_bihomogeneous_coordinates common
  have hd := valuation_cover_family connected common space (inverse (presentation aev_100) space) finite extend hp
  filtered_piece_le_homogeneous_image aev_100 (atlas h.homogeneous_ideal_dependence aev_100 (model h.scheme_criterion_1) away (eventually_transfer_to_alg_closed_fields away) intermediate_field_ideal_condition_6) (glue aev_100 away two) exi_138 frame
    (dense_rational_place_criterion exists_bihomogeneous_coordinates h.cover points hc (finite_parameter_condition_1 points hc) (absolute_value_extension_estimate h.bounded points)
      (submodule_descent h.finrank_span_aeval_le h.dominating_valuation_eq_local_ring points)) hp hd finite_coordinate_condition_14 (form exists_bihomogeneous_coordinates comb hd finite_coordinate_condition_14) canonical positive

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
