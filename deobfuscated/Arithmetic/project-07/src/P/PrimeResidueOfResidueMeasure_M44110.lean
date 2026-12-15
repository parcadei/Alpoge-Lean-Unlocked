import P.HeightTransfer_M79558
import P.ResidueMeasureCondition_M94441
import P.MemSupMultiplesIff_M70776

namespace w_arith.E.SubmoduleLimitModel

def prime_residue_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → siegel_family_of_coordinate_data
def prime_congruence_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → siegel_family_update_pair
def terminal_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → siegel_family_matrix_transform
def height_transfer_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → HeightTransfer_1
def prime_residue_bound_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → height_transfer_prime_residue_bound
def initial_hypothesis_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → zeta_distance_and_bilinear_identities
def standing_hypothesis : Prop := residue_measure_condition_3 → prime_residue_condition_7 → valued_derivation_sq_bound
def prime_congruence_hypothesis_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → paired_weight_condition_1
def primary_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → height_transfer_prime_residue_bound → paired_weight_condition_1 → prime_power_coordinate_dist_bound
def secondary_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → HeightTransfer_1 → height_transfer_prime_residue_bound → paired_weight_condition_1 → prime_power_coordinate_dist_bound → exists_bounded_backward_orbit_witness
def basic_assumption : Prop := residue_measure_condition_3 → prime_residue_condition_7 → modular_action_condition
def auxiliary_assumption : Prop := residue_measure_condition_3 → prime_residue_condition_7 → backward_orbit_bound_pointwise_transfer
def residue_distance_bound_of_permutation : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_condition_33
def modular_compatibility_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_condition_33 → backward_orbit_bound_permute
def general_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_condition_50
def local_hypothesis_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_bound_13
def global_hypothesis_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_hypothesis_4
def prime_divisibility_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → backward_orbit_bound_of_composition
def coprimality_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → HeightTransfer_1 → weight_sum_estimate
def residue_lifting_condition_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → HeightTransfer_1 → modular_relation_condition_3
def residue_class_transfer_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → backward_orbit_bound_pointwise_transfer → periodic_submodule_parameter_transfer
def prime_modulus_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → periodic_submodule_zero_extension
def residue_class_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → residue_class_condition_9
def modular_relation_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → periodic_submodule_integer_scaling
def residue_compatibility_of_weight_sum : Prop := residue_measure_condition_3 → prime_residue_condition_7 → weight_sum_estimate → residue_compatibility_condition
def modular_growth_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → modular_growth_condition_1
def prime_modulus_of_height_transfer_and_reduction : Prop := residue_measure_condition_3 → prime_residue_condition_7 → HeightTransfer_1 → zeta_distance_and_bilinear_identities → modular_relation_condition_3 → prime_modulus_condition_2
def realization_condition_2 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → zeta_distance_and_bilinear_identities → modular_reduction_condition_2
def modular_bound_of_residue_measure : Prop := residue_measure_condition_3 → prime_residue_condition_7 → modular_bound_condition
def congruence_bound_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → backward_orbit_bound_map
def modular_solution_of_modulus_and_reduction : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_modulus_condition_2 → modular_reduction_condition_2 → modular_solution_condition
def modular_counting_of_residue_hypotheses : Prop := residue_measure_condition_3 → prime_residue_condition_7 → modular_counting_condition
def degree_bound_of_natural_scaling : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_congruence_condition_10
def derivative_support_of_prime_residue : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → derivative_support_condition
def conclusion_condition_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → derivative_expansion_condition

end w_arith.E.SubmoduleLimitModel
