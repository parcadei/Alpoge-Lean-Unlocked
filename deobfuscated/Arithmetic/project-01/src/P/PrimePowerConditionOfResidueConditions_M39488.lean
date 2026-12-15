import P.SharpMordellBound_M56630
import P.PrimeResidueOfResidueMeasure_M44110

namespace w_arith.E.ResidueIndices
open w_arith.E.SubmoduleLimitModel

def orbit_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → nonempty_approximate_root_translations
def projective_orbit_bound : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → valuation_bound_update_index_pair
def prime_power_condition_of_residue_conditions : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → mordell_prime_power_condition
def prime_reduction_of_residue_conditions_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_reduction_condition_1
def initial_base_hypothesis : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → mordell_prime_residue_condition
def initial_auxiliary_hypothesis : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_reduction_condition_1 → modular_congruence_condition
def prime_residue_condition_of_reduction : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_reduction_condition_1 → local_test_eq_of_affine_relations
def residue_field_condition_of_congruence : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_reduction_condition_1 → modular_congruence_condition → local_test_eq_of_affine_relations → prime_weighted_distance_estimate
def initial_comparison_hypothesis : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → sharp_mordell_bound_1
def prime_residue_condition_of_congruence_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_reduction_condition_1 → modular_congruence_condition → residue_mod_prime_condition
def residue_weight_bounds_of_mordell_bound : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_reduction_condition_1 → modular_congruence_condition → local_test_eq_of_affine_relations → mordell_prime_residue_condition → sharp_mordell_bound_1 → residue_mod_prime_condition → residue_weight_bounds_1
def uniform_orbit_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → sharp_mordell_and_prime_conditions → modular_prime_condition_6
def initial_reduction_hypothesis : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_residue_property → modular_prime_condition_6

end w_arith.E.ResidueIndices
