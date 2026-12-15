import P.ResidueLiftingOfMeasureAndPrimeResidue_M64945

namespace w_arith.E.IntegralZeroSetBounds
open w_arith.E.SubmoduleLimitModel

theorem residue_measure_comparison_1 (hV : residue_measure_condition_3) (hW : prime_residue_condition_7) (hR : prime_residue_class_condition_1)
    (h_arg_4809 : residue_lifting_of_measure_and_prime_residue)
    (h_arg_6034 : residue_matrix_of_measure_and_prime_residue)
    (h_arg_12760 : residue_estimate_of_measure_and_prime_residue)
    (h_arg_7070 : arithmetic_prime_of_residue_conditions)
    (h_arg_10206 : residue_class_of_measure_and_prime_residue)
    (h_arg_4316 : prime_place_of_arithmetic_prime_and_residue)
    (h_arg_6657 : initial_structural_hypothesis)
    (h_arg_9386 : initial_auxiliary_condition)
    (h_arg_912 : modular_orbit_of_residue_conditions)
    (h_arg_6563 : prime_reduction_of_residue_conditions)
    (h_arg_806 : prime_modulus_of_measure_and_prime_residue)
    (h_arg_3647 : closure_condition_2)
    (h_arg_1427 : initial_comparison_hypothesis_1)
    (h_arg_896 : terminal_condition_1) : prime_congruence_condition_19 := by
  have h_loc_609 : residue_lifting_condition_2 := h_arg_4809 hV hW
  have h_loc_9635 : prime_place_residue_matrix_condition := h_arg_6034 hV hW
  have h_loc_15034 : residue_estimate_condition_1 := h_arg_12760 hV hW
  have h_loc_259 : orbit_sum_and_distance_bounds := h_arg_7070 hV hW hR h_loc_609 h_loc_9635 h_loc_15034
  have h_loc_6989 : residue_class_condition := h_arg_10206 hV hW
  have h_loc_6481 : place_above_prime_condition := h_arg_4316 hV hW hR h_loc_259
  have h_loc_5201 : exists_independent_modular_observables := h_arg_6657 hV hW
  have h_loc_5108 : prime_residue_property_2 := h_arg_9386 hV hW
  have h_loc_10730 : modular_orbit_condition := h_arg_912 hV hW hR
  have h_loc_15629 : prime_reduction_condition_19 := h_arg_6563 hV hW hR
  have h_loc_22047 : algebraic_coordinate_condition_smul := h_arg_806 hV hW
  have h_loc_21900 : algebraic_coordinate_condition_of_dist_le := h_arg_3647 hV hW
  have h_loc_10282 : algebraic_coordinate_condition_mono := h_arg_1427 hV hW
  have h_loc_22127 : modular_compatibility_condition_1 := h_arg_896 hV hW
  exact ⟨h_loc_609, h_loc_9635, h_loc_15034, h_loc_259, h_loc_6481, h_loc_6989, h_loc_5201,
      h_loc_5108, h_loc_10730,
    h_loc_15629, h_loc_22047, h_loc_21900, h_loc_10282, h_loc_22127⟩

end w_arith.E.IntegralZeroSetBounds
