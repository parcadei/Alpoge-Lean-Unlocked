import P.SupportedRationalLift_M32739

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

structure NormalLevelSubgroup : Prop where
  mem_weight_subgroup_of_block_diagonal : matrix_analyticity_hypothesis
  integral_of_derivation_valuation_bounds : analytic_map_measure_condition
  first : DirectionalDerivativeIdentities
  second : SecondDerivativeLinearity

structure AnalyticLevelHypotheses : Prop extends NormalLevelSubgroup where
  germ : local_section_box_parametrization
  mass : fiber_counting_box_parametrization
  form : DifferentialExactnessHypotheses

def core_transfer_condition : Prop := DirectionalDerivativeIdentities → SecondDerivativeLinearity

def auxiliary_growth_condition : Prop := NormalLevelSubgroup → analytic_map_differential_condition → analytic_coordinate_condition_16

def differentiability_of_normal_level_coordinates : Prop := NormalLevelSubgroup → analytic_coordinate_condition_16 → integrable_derivation_defect_integral_nonpos

def core_uniqueness_1 : Prop := NormalLevelSubgroup → analytic_differentiability_condition_24

def auxiliary_comparison_condition : Prop := NormalLevelSubgroup → analytic_differentiability_condition_24 → exponential_decay_with_directional_bound

def local_marked_line_data_of_normal_level : Prop := NormalLevelSubgroup → LocalMarkedLineData

def core_reduction_condition_2 : Prop := NormalLevelSubgroup → analytic_differential_condition_10

def cut_out_in_weight_of_norm_mean : Prop := NormalLevelSubgroup → CutOutInWeight_1

def core_boundedness_1 : Prop := NormalLevelSubgroup → polynomial_nonzero_locus_exhaustion

def siegel_generator_of_lift : Prop := NormalLevelSubgroup → tangent_coordinate_measure_condition

def analytic_growth_of_normal_level_subgroup : Prop := NormalLevelSubgroup → local_section_box_parametrization

def core_finiteness_3 : Prop := local_section_box_parametrization → fiber_counting_box_parametrization

def polynomial_elimination_auxiliary_condition : Prop := NormalLevelSubgroup → local_section_box_parametrization → DifferentialExactnessHypotheses

def core_approximation : Prop := AnalyticLevelHypotheses → frame_genus_sum_condition → integrable_derivation_defect_integral_nonpos → local_defect_integrable_and_integral_nonpos

def valuation_comparison_of_weighted_integral : Prop := AnalyticLevelHypotheses → weighted_integral_identity → vanishing_of_independent_coordinate_tests

def auxiliary_lifting_condition : Prop := AnalyticLevelHypotheses → exponential_decay_with_directional_bound → vanishing_of_independent_coordinate_tests → local_defect_integrable_and_integral_nonpos → tangent_coordinate_measure_condition → differentiable_map_condition

def auxiliary_reduction_condition : Prop := AnalyticLevelHypotheses → domination_or_nonnegative_separator → exists_weighted_l2_derivative_solution

def polynomial_relation_principle : Prop := AnalyticLevelHypotheses → differential_data_analytic_condition → Regular_1

def auxiliary_compatibility_condition : Prop := AnalyticLevelHypotheses → LocalMarkedLineData → differentiable_map_condition → exists_weighted_l2_derivative_solution → Regular_1 → period_function_condition

def differential_measure_of_analytic_matrix : Prop := AnalyticLevelHypotheses → admissible_prime_weights → differential_measure_condition_7

def auxiliary_existence_condition_1 : Prop := AnalyticLevelHypotheses → admissible_prime_weights → CutOutInWeight_1 → analytic_differential_condition_10 → SupportedRationalLift

def core_extension_3 : Prop := AnalyticLevelHypotheses → admissible_prime_weights → analytic_differential_condition_10 → SupportedRationalLift → period_function_condition → exists_weighted_germ_extension

def auxiliary_uniformity_condition : Prop := AnalyticLevelHypotheses → admissible_prime_weights → analytic_differential_condition_10 → differential_measure_condition_7 → exists_weighted_germ_extension → exists_weighted_germ_extension_on_preimage

def core_reduction_2 : Prop := AnalyticLevelHypotheses → PolynomialEliminationData → exists_subseq_tendsto_differentiable_germ

def differential_regularity_of_level_hypotheses : Prop := AnalyticLevelHypotheses → exists_subseq_tendsto_differentiable_germ → directional_derivative_nonneg_criterion

def continuous_section_of_differential_regularity : Prop := AnalyticLevelHypotheses → polynomial_nonzero_locus_exhaustion → exists_weighted_germ_extension_on_preimage → directional_derivative_nonneg_criterion → continuous_section_condition

def scheme_setting_of_growth_and_differentials : Prop := local_section_box_parametrization → extend_family_off_zero_locus → meromorphic_differential_condition_1 → SchemeSetting_1

def core_uniformity_1 : Prop := admissible_prime_weights → differentiable_section_condition

def number_field_abs_height_condition : Prop := AnalyticLevelHypotheses → admissible_prime_weights → analytic_differential_condition_10 → analytic_derivative_condition → SchemeSetting_1 → differentiable_section_condition → continuous_section_condition →
    GermEmbedding

def core_normalization : Prop := admissible_prime_weights → valued_field_extension_condition_3 → GermEmbedding → weighted_sq_integral_interpolation

structure ModelLiftingPrinciples : Prop where
  first_order_pair_hom : DirectionalDerivativeIdentities
  witt_polynomial_ideal : core_transfer_condition
  exp_integrable_of_level : auxiliary_growth_condition
  exp_integrability_transfer : differentiability_of_normal_level_coordinates
  partition : frame_genus_sum_condition
  finite_set_weight_2 : core_uniqueness_1
  exp_bound_of_differentiable : auxiliary_comparison_condition
  dedekind_condition_of_level : local_marked_line_data_of_normal_level
  structural_condition_17 : core_reduction_condition_2
  cut : cut_out_in_weight_of_norm_mean
  lintegral_le_of_superlevel_le : core_boundedness_1
  theta_subobject : admissible_prime_weights
  density : analytic_derivative_condition
  project : weighted_integral_identity
  finsupp_of_data : domination_or_nonnegative_separator
  diagonal : PolynomialEliminationData
  weight_factor : siegel_generator_of_lift
  core_condition_12 : analytic_growth_of_normal_level_subgroup
  mass_of_germ : core_finiteness_3
  structural_condition_14 : polynomial_elimination_auxiliary_condition
  exp_integrable_of_partition : core_approximation
  decompose : valuation_comparison_of_weighted_integral
  integrable_of_decomposition : auxiliary_lifting_condition
  continuous_of_finite_support : auxiliary_reduction_condition
  regular : polynomial_relation_principle
  matrix_subring : auxiliary_compatibility_condition
  exists_real_pair_transform_of_imaginary_part : differential_measure_of_analytic_matrix
  eventually_exists_prime_measure_data : auxiliary_existence_condition_1
  measure_bound_of_log_estimate : core_extension_3
  base_condition_12 : auxiliary_uniformity_condition
  modular_condition : core_reduction_2
  limit : differential_regularity_of_level_hypotheses
  polynomial_condition_of_limit : continuous_section_of_differential_regularity
  exists_filtered_section_of_degree_zero : scheme_setting_of_growth_and_differentials
  structural_condition_23 : core_uniformity_1
  extension : number_field_abs_height_condition
  finite_ennreal_property : core_normalization

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (analytic_matrix_condition_11 : matrix_analyticity_hypothesis) (analytic_measure_law : analytic_map_measure_condition)
    (base_condition_8 : analytic_map_differential_condition) (compatibility_condition : differential_data_analytic_condition) (polynomial_property_of_reduction : extend_family_off_zero_locus) (intermediate_field_condition_86 : meromorphic_differential_condition_1)
    (polynomial_valuation_condition_7 : valued_field_extension_condition_3) : GermEmbedding ∧ weighted_sq_integral_interpolation := by
  have first_order_pair_hom : DirectionalDerivativeIdentities := s.first_order_pair_hom
  have witt_polynomial_ideal : SecondDerivativeLinearity := s.witt_polynomial_ideal first_order_pair_hom
  have exists_map_of_projective_relations : NormalLevelSubgroup := ⟨analytic_matrix_condition_11, analytic_measure_law, first_order_pair_hom, witt_polynomial_ideal⟩
  have exp_integrable_of_level : analytic_coordinate_condition_16 := s.exp_integrable_of_level exists_map_of_projective_relations base_condition_8
  have exp_integrability_transfer : integrable_derivation_defect_integral_nonpos := s.exp_integrability_transfer exists_map_of_projective_relations exp_integrable_of_level
  have partition : frame_genus_sum_condition := s.partition
  have finite_set_weight_2 : analytic_differentiability_condition_24 := s.finite_set_weight_2 exists_map_of_projective_relations
  have exp_bound_of_differentiable : exponential_decay_with_directional_bound := s.exp_bound_of_differentiable exists_map_of_projective_relations finite_set_weight_2
  have dedekind_condition_of_level : LocalMarkedLineData := s.dedekind_condition_of_level exists_map_of_projective_relations
  have structural_condition_17 : analytic_differential_condition_10 := s.structural_condition_17 exists_map_of_projective_relations
  have cut : CutOutInWeight_1 := s.cut exists_map_of_projective_relations
  have lintegral_le_of_superlevel_le : polynomial_nonzero_locus_exhaustion := s.lintegral_le_of_superlevel_le exists_map_of_projective_relations
  have theta_subobject : admissible_prime_weights := s.theta_subobject
  have density : analytic_derivative_condition := s.density
  have project : weighted_integral_identity := s.project
  have finsupp_of_data : domination_or_nonnegative_separator := s.finsupp_of_data
  have diagonal : PolynomialEliminationData := s.diagonal
  have weight_factor : tangent_coordinate_measure_condition := s.weight_factor exists_map_of_projective_relations
  have core_condition_12 : local_section_box_parametrization := s.core_condition_12 exists_map_of_projective_relations
  have mass_of_germ : fiber_counting_box_parametrization := s.mass_of_germ core_condition_12
  have structural_condition_14 : DifferentialExactnessHypotheses := s.structural_condition_14 exists_map_of_projective_relations core_condition_12
  have h_loc_5764 : AnalyticLevelHypotheses := ⟨exists_map_of_projective_relations, core_condition_12, mass_of_germ, structural_condition_14⟩
  have exp_integrable_of_partition : local_defect_integrable_and_integral_nonpos := s.exp_integrable_of_partition h_loc_5764 partition exp_integrability_transfer
  have decompose : vanishing_of_independent_coordinate_tests := s.decompose h_loc_5764 project
  have integrable_of_decomposition : differentiable_map_condition := s.integrable_of_decomposition
    h_loc_5764 exp_bound_of_differentiable decompose exp_integrable_of_partition weight_factor
  have continuous_of_finite_support : exists_weighted_l2_derivative_solution := s.continuous_of_finite_support h_loc_5764 finsupp_of_data
  have regular : Regular_1 := s.regular h_loc_5764 compatibility_condition
  have matrix_subring : period_function_condition := s.matrix_subring
    h_loc_5764 dedekind_condition_of_level integrable_of_decomposition continuous_of_finite_support regular
  have exists_real_pair_transform_of_imaginary_part : differential_measure_condition_7 := s.exists_real_pair_transform_of_imaginary_part h_loc_5764 theta_subobject
  have eventually_exists_prime_measure_data : SupportedRationalLift := s.eventually_exists_prime_measure_data h_loc_5764 theta_subobject cut structural_condition_17
  have measure_bound_of_log_estimate : exists_weighted_germ_extension := s.measure_bound_of_log_estimate
    h_loc_5764 theta_subobject structural_condition_17 eventually_exists_prime_measure_data matrix_subring
  have base_condition_12 : exists_weighted_germ_extension_on_preimage := s.base_condition_12
    h_loc_5764 theta_subobject structural_condition_17 exists_real_pair_transform_of_imaginary_part measure_bound_of_log_estimate
  have modular_condition : exists_subseq_tendsto_differentiable_germ := s.modular_condition h_loc_5764 diagonal
  have limit : directional_derivative_nonneg_criterion := s.limit h_loc_5764 modular_condition
  have polynomial_condition_of_limit : continuous_section_condition := s.polynomial_condition_of_limit h_loc_5764 lintegral_le_of_superlevel_le base_condition_12 limit
  have exists_filtered_section_of_degree_zero : SchemeSetting_1 := s.exists_filtered_section_of_degree_zero core_condition_12 polynomial_property_of_reduction intermediate_field_condition_86
  have structural_condition_23 : differentiable_section_condition := s.structural_condition_23 theta_subobject
  have extension : GermEmbedding := s.extension
    h_loc_5764 theta_subobject structural_condition_17 density exists_filtered_section_of_degree_zero structural_condition_23 polynomial_condition_of_limit
  have finite_ennreal_property : weighted_sq_integral_interpolation := s.finite_ennreal_property theta_subobject polynomial_valuation_condition_7 extension
  exact ⟨extension, finite_ennreal_property⟩

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
