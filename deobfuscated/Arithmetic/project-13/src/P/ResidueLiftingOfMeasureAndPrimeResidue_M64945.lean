import P.PlaceAbovePrimeCondition_M85672
import P.HeightTransfer_M79558
import P.ResidueMeasureCondition_M94441
import P.MemSupMultiplesIff_M70776

namespace w_arith.E.IntegralZeroSetBounds
open w_arith.E.SubmoduleLimitModel

def residue_lifting_of_measure_and_prime_residue : Prop := residue_measure_condition_3 → prime_residue_condition_7 → residue_lifting_condition_2
def residue_matrix_of_measure_and_prime_residue : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_place_residue_matrix_condition
def residue_estimate_of_measure_and_prime_residue : Prop := residue_measure_condition_3 → prime_residue_condition_7 → residue_estimate_condition_1
def arithmetic_prime_of_residue_conditions : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → residue_lifting_condition_2 → prime_place_residue_matrix_condition → residue_estimate_condition_1 →
    orbit_sum_and_distance_bounds
def residue_class_of_measure_and_prime_residue : Prop := residue_measure_condition_3 → prime_residue_condition_7 → residue_class_condition
def prime_place_of_arithmetic_prime_and_residue : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → orbit_sum_and_distance_bounds → place_above_prime_condition
def initial_structural_hypothesis : Prop := residue_measure_condition_3 → prime_residue_condition_7 → exists_independent_modular_observables
def initial_auxiliary_condition : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_property_2
def modular_orbit_of_residue_conditions : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → modular_orbit_condition
def prime_reduction_of_residue_conditions : Prop := residue_measure_condition_3 → prime_residue_condition_7 → prime_residue_class_condition_1 → prime_reduction_condition_19
def prime_modulus_of_measure_and_prime_residue : Prop := residue_measure_condition_3 → prime_residue_condition_7 → algebraic_coordinate_condition_smul
def closure_condition_2 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → algebraic_coordinate_condition_of_dist_le
def initial_comparison_hypothesis_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → algebraic_coordinate_condition_mono
def terminal_condition_1 : Prop := residue_measure_condition_3 → prime_residue_condition_7 → modular_compatibility_condition_1

end w_arith.E.IntegralZeroSetBounds
