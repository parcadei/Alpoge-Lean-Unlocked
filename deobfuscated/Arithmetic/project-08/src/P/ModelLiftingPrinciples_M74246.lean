import P.ResidueFieldSpecialization_M24185
import P.ResidueMeasureCondition_M94441
import P.MemSupMultiplesIff_M70776
import P.HeightTransfer_M79558
import P.SharpMordellBound_M56630
import P.RationalMatrixConditionOfEtaleSolution_M56936
import P.PlaceAbovePrimeCondition_M85672
import P.SmoothTransitionChainRule_M87777
import P.FiniteListCondition_M08194

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

structure SubmoduleLimitHypotheses : Prop where
  var : residue_measure_condition_3
  exists_uniform_growth_constants : prime_residue_condition_7
  rep : SubmoduleLimitModel.prime_residue_class_condition_1
  prime_residue_condition_holds_13 : SubmoduleLimitModel.derivative_support_and_expansion
  fib : ResidueIndices.prime_residue_property
  modular_generating_condition_holds : ResidueIndices.modular_generating_condition
  steps : ArithmeticHypotheses.core_comparison_condition
  eventually_transfer_to_alg_closed_fields : IntegralZeroSetBounds.prime_congruence_condition_19
  exact : BlockNormalForm.LatticeSpanningWitness
  differential_membership_iff : PrimeListAlgorithms.list_selection_condition_1

def real_bound_condition : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), ContainsSpecialLinear_1 n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ sample_points J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (sample_points J t Q).card ≤ t ^ 3
def real_comparison_condition : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant_1 m : ℝ) ≤ J →
  (SubmoduleExpr 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ auxiliaryConstant_1 m

def core_existence_condition : Prop := SubmoduleLimitHypotheses → block_model_weight_bound
def finite_prime_of_limits_and_prime_family : Prop := SubmoduleLimitHypotheses → block_model_weight_bound → scale_separation_for_quotient_block
def finite_prime_criterion_of_limits_and_finiteness : Prop := SubmoduleLimitHypotheses → block_model_weight_bound → scale_separation_for_quotient_block → block_model_prime_distribution_condition
def nonnegative_real_condition : Prop := SubmoduleLimitHypotheses → block_model_weight_bound → scale_separation_for_quotient_block → block_model_finite_weight_condition
def nonnegative_scale_condition : Prop := SubmoduleLimitHypotheses → block_model_weight_bound → scale_separation_for_quotient_block → block_model_nonnegative_weight_bound
def core_assumption_1 : Prop := SubmoduleLimitHypotheses → prime_index_condition
def disjoint_blocks_core_compatibility_condition : Prop := SubmoduleLimitHypotheses → prime_index_condition → finite_prime_condition_6
def nonnegative_real_bound_condition : Prop := SubmoduleLimitHypotheses → prime_finite_family_condition_1
def disjoint_blocks_core_boundedness_condition : Prop := SubmoduleLimitHypotheses → prime_index_condition → lie_representation_approximation_bounds
def real_approximation_condition : Prop := SubmoduleLimitHypotheses → finite_prime_family_condition_1
def finite_prime_index_of_submodule_limits : Prop := SubmoduleLimitHypotheses → finite_prime_index_condition
def disjoint_index_blocks_core_condition : Prop := SubmoduleLimitHypotheses → finite_prime_index_condition → finite_prime_condition_1
def disjoint_blocks_core_bound : Prop := SubmoduleLimitHypotheses → finite_prime_projector_condition
def core_admissibility : Prop := SubmoduleLimitHypotheses → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → finite_type_prime_condition
def core_hypotheses_1 : Prop := SubmoduleLimitHypotheses → polynomial_parameter_bound
def core_estimate_2 : Prop := SubmoduleLimitHypotheses → projector_finite_prime_condition
def index_block_core_compatibility : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds
def index_block_core_bound_condition : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → valuation_adapted_coordinate_condition
def core_regularity_1 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3
def core_boundedness : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3 → prime_avoidance_and_weight_condition
def core_finiteness : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_condition_6 → finite_prime_family_condition_2
def core_integrality : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → prime_index_condition → finite_type_prime_condition → prime_cardinality_condition
def core_descent_1 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_projector_condition → finite_prime_bound
def core_reduction_condition_3 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3 → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → finite_prime_projector_condition → finite_prime_bound → prime_family_finiteness_condition
def core_extension : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → valuation_adapted_coordinate_condition → prime_finite_family_condition_1 → finite_nilpotence_condition
def disjoint_blocks_core_existence : Prop := SubmoduleLimitHypotheses → prime_family_finiteness_condition → finite_prime_condition_11
def core_specialization : Prop := SubmoduleLimitHypotheses → prime_index_condition → prime_family_finiteness_condition → finite_nilpotence_condition → finite_prime_condition_11 → finite_type_prime_condition_1
def core_uniformity : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3 → prime_avoidance_and_weight_condition → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → prime_counting_hypothesis
def core_non_degeneracy : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → valuation_adapted_coordinate_condition → finite_prime_family_condition_1 → prime_family_finiteness_condition → finite_prime_family_estimate_1
def core_growth_condition : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3 → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → prime_family_condition
def index_block_core_extension_condition : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → finite_prime_index_condition → prime_average_bound
def uniform_core_condition : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → valuation_adapted_coordinate_condition → finite_prime_family_condition_1 → prime_density_hypothesis
def finite_residue_of_submodule_limits : Prop := SubmoduleLimitHypotheses → nonempty_weighted_representative_family
def disjoint_index_blocks_core_hypothesis : Prop := SubmoduleLimitHypotheses → arithmetic_matrix_specialization_condition
def core_uniqueness : Prop := SubmoduleLimitHypotheses → arithmetic_matrix_specialization_condition → place_system_condition_under_eval
def core_finiteness_2 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3 → prime_index_condition → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → arithmetic_matrix_rank_condition
def disjoint_blocks_core_comparison : Prop := SubmoduleLimitHypotheses → prime_index_condition → finite_prime_condition_6 → arithmetic_matrix_lifting_condition
def core_reduction_3 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3 → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → prime_index_condition → arithmetic_matrix_lifting_condition → arithmetic_matrix_periodicity
def finite_model_condition : Prop := SubmoduleLimitHypotheses → finite_prime_family_condition_3 → prime_index_condition → arithmetic_matrix_specialization_condition → arithmetic_matrix_condition_7
def core_extension_2 : Prop := SubmoduleLimitHypotheses → number_field_matrix_specialization_condition
def core_arithmetic_condition_3 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → prime_finite_family_condition_1 → number_field_matrix_specialization_condition → specialization_number_field_matrix_condition
def disjoint_blocks_core_compatibility : Prop := SubmoduleLimitHypotheses → finite_prime_condition_6 → finite_prime_condition_1 → arithmetic_matrix_condition_7 → number_field_matrix_specialization_condition → arithmetic_matrix_condition_2
def core_geometric_condition : Prop := SubmoduleLimitHypotheses → place_system_condition_under_eval → specialization_number_field_matrix_condition → arithmetic_matrix_condition_2 → arithmetic_matrix_condition_1
def core_analytic_condition_2 : Prop := SubmoduleLimitHypotheses → prime_index_condition → finite_prime_condition_6 → arithmetic_matrix_condition_1 → polynomial_parameter_bound → arithmetic_matrix_reduction
def core_descent : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_condition_6 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → residue_specialization_field_condition
def core_stability : Prop := SubmoduleLimitHypotheses → prime_index_condition → nonempty_weighted_representative_family → arithmetic_matrix_condition_1 → arithmetic_matrix_bound_2
def index_block_core_hypothesis : Prop := SubmoduleLimitHypotheses → specialization_number_field_matrix_condition → arithmetic_matrix_condition_2 → arithmetic_matrix_comparison
def core_conclusion_3 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_family_condition_3 → prime_index_condition → finite_prime_condition_6 → finite_prime_condition_1 → arithmetic_matrix_rank_condition → arithmetic_matrix_condition_7 → specialization_number_field_matrix_condition → arithmetic_matrix_condition_2 → matrix_subgroup_condition
def disjoint_index_blocks_hypothesis : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → finite_prime_condition_6 → finite_prime_condition_1 → prime_finite_family_condition_1 → lie_representation_approximation_bounds → projector_finite_prime_condition → arithmetic_matrix_condition_1 → arithmetic_matrix_reduction → residue_specialization_field_condition → Liouville
def index_block_hypothesis_1 : Prop := SubmoduleLimitHypotheses → scaled_rounding_of_valuative_rank_one_bounds → prime_finite_family_condition_1 → specialization_number_field_matrix_condition → arithmetic_matrix_condition_2 → ResidueFieldSpecialization
def core_algebraic_condition : Prop := SubmoduleLimitHypotheses → number_field_matrix_condition_9
def index_block_core_comparison_condition : Prop := SubmoduleLimitHypotheses → masked_coefficient_condition
def core_valuation_condition : Prop := SubmoduleLimitHypotheses → number_field_matrix_condition_9 → masked_coefficient_condition → prime_bound_of_matrix_estimate
def core_height_condition : Prop := SubmoduleLimitHypotheses → number_field_matrix_condition_9 → masked_coefficient_condition → arithmetic_matrix_specialization_condition → finite_prime_condition_2 → arithmetic_matrix_periodicity → arithmetic_matrix_bound_2 → arithmetic_matrix_comparison → matrix_subgroup_condition → Liouville → ResidueFieldSpecialization → prime_bound_of_matrix_estimate → matrix_scale_transfer
def index_block_core_compatibility_condition : Prop := SubmoduleLimitHypotheses → real_bound_condition
def real_norm_condition : Prop := SubmoduleLimitHypotheses → real_comparison_condition

structure ModelLiftingPrinciples : Prop where
  log_exp_identity : core_existence_condition
  log_condition_1 : finite_prime_of_limits_and_prime_family
  log_condition : finite_prime_criterion_of_limits_and_finiteness
  log_comparison : nonnegative_real_condition
  log_estimate_3 : nonnegative_scale_condition
  nnreal_estimate : core_assumption_1
  measure_independence_eq : disjoint_blocks_core_compatibility_condition
  log_scale_condition : nonnegative_real_bound_condition
  real_identity : disjoint_blocks_core_boundedness_condition
  logarithmic_bound : real_approximation_condition
  log_estimate_4 : finite_prime_index_of_submodule_limits
  finite_set_identity : disjoint_index_blocks_core_condition
  finite_norm_bound_7 : disjoint_blocks_core_bound
  prime_weight_estimate_2 : core_admissibility
  upperBound : core_hypotheses_1
  matrix_norm_cutoff : core_estimate_2
  finite_family_eq : index_block_core_compatibility
  finite_index_identity : index_block_core_bound_condition
  finset_card_eq : core_regularity_1
  fin_spec : core_boundedness
  finset_identity_1 : core_finiteness
  number_field_valuation_spec_1 : core_integrality
  finset_spec_1 : core_descent_1
  number_field_prime_criterion_3 : core_reduction_condition_3
  prime_measure_spec : core_extension
  nnreal_log_spec : disjoint_blocks_core_existence
  nnreal_log_bound : core_specialization
  real_log_identity_1 : core_uniformity
  number_field_norm_bound_2 : core_non_degeneracy
  nnreal_log_estimate : core_growth_condition
  finite_family_bound_11 : index_block_core_extension_condition
  prime_cardinality_bound_1 : uniform_core_condition
  logarithmic_comparison : finite_residue_of_submodule_limits
  residue_identity_1 : disjoint_index_blocks_core_hypothesis
  prime_residue_identity : core_uniqueness
  nnreal_real_spec : core_finiteness_2
  nnreal_coe_relation : disjoint_blocks_core_comparison
  finite_nnreal_bound : core_reduction_3
  residue_finset_identity : finite_model_condition
  prime_finset_spec : core_extension_2
  nat_bound_1 : core_arithmetic_condition_3
  number_field_card_bound_1 : disjoint_blocks_core_compatibility
  real_bound_identity : core_geometric_condition
  log_bound_spec : core_analytic_condition_2
  corner : core_descent
  finite_nnreal_condition : core_stability
  prime_fintype_spec : index_block_core_hypothesis
  congruence : core_conclusion_3
  liouville : disjoint_index_blocks_hypothesis
  reduction : index_block_hypothesis_1
  natural_number_estimate_2 : core_algebraic_condition
  polynomial_parts : index_block_core_comparison_condition
  number_field_finset_spec : core_valuation_condition
  nat_bound : core_height_condition
  finite_set_bound_5 : index_block_core_compatibility_condition
  auxiliary_constant_log_bounds : real_norm_condition

end w_arith.E.RationalUltrascale
