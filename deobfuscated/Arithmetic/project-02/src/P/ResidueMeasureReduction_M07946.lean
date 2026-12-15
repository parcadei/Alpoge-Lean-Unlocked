import P.PrimePowerConditionOfResidueConditions_M39488

namespace w_arith.E.ResidueIndices
open w_arith.E.SubmoduleLimitModel

theorem combined_parameter_bound_2 (hV : residue_measure_condition_3) (hW : prime_residue_condition_7) (hR : prime_residue_class_condition_1)
    (h_arg_7324 : orbit_condition)
    (h_arg_2633 : projective_orbit_bound)
    (h_arg_10144 : prime_power_condition_of_residue_conditions)
    (h_arg_14333 : prime_reduction_of_residue_conditions_1)
    (h_arg_5963 : initial_base_hypothesis)
    (h_arg_8298 : initial_auxiliary_hypothesis)
    (h_arg_2248 : prime_residue_condition_of_reduction)
    (h_arg_1787 : residue_field_condition_of_congruence)
    (h_arg_7525 : initial_comparison_hypothesis)
    (h_arg_9552 : prime_residue_condition_of_congruence_1)
    (h_arg_11357 : residue_weight_bounds_of_mordell_bound) :
    sharp_mordell_and_prime_conditions := by
  have h_loc_6100 : nonempty_approximate_root_translations := h_arg_7324 hV hW hR
  have h_loc_24647 : valuation_bound_update_index_pair := h_arg_2633 hV hW hR
  have finite_exp_of_residue_measure : mordell_prime_power_condition := h_arg_10144 hV hW hR
  have uniform_polynomial_criterion_of_affine_relations : prime_reduction_condition_1 := h_arg_14333 hV hW hR
  have weight_integral_prime_residue_condition_holds : mordell_prime_residue_condition := h_arg_5963 hV hW hR
  have modular_congruence_of_prime_reduction : modular_congruence_condition := h_arg_8298 hV hW hR uniform_polynomial_criterion_of_affine_relations
  have finite_condition_of_prime_reduction : local_test_eq_of_affine_relations := h_arg_2248 hV hW hR uniform_polynomial_criterion_of_affine_relations
  have residue_condition_of_interpolation : prime_weighted_distance_estimate := h_arg_1787 hV hW hR uniform_polynomial_criterion_of_affine_relations modular_congruence_of_prime_reduction finite_condition_of_prime_reduction
  have sharp_mordell_estimate : sharp_mordell_bound_1 := h_arg_7525 hV hW hR
  have residue_pair_value_2 : residue_mod_prime_condition := h_arg_9552 hV hW hR uniform_polynomial_criterion_of_affine_relations modular_congruence_of_prime_reduction
  have h_loc_15846 : residue_weight_bounds_1 := h_arg_11357 hV hW hR uniform_polynomial_criterion_of_affine_relations modular_congruence_of_prime_reduction finite_condition_of_prime_reduction weight_integral_prime_residue_condition_holds sharp_mordell_estimate residue_pair_value_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem residue_bound_of_prime_conditions (hV : residue_measure_condition_3) (hW : prime_residue_condition_7) (hR : prime_residue_class_condition_1) (hF : sharp_mordell_and_prime_conditions) (h_arg_3254 : uniform_orbit_condition) : modular_generating_condition :=
  h_arg_3254 hV hW hR hF

theorem residue_measure_reduction (hV : residue_measure_condition_3) (hW : prime_residue_condition_7) (hR : prime_residue_class_condition_1)
    (h_arg_10144 : prime_power_condition_of_residue_conditions)
    (h_arg_14333 : prime_reduction_of_residue_conditions_1)
    (h_arg_5963 : initial_base_hypothesis)
    (h_arg_8298 : initial_auxiliary_hypothesis)
    (h_arg_2248 : prime_residue_condition_of_reduction)
    (h_arg_1787 : residue_field_condition_of_congruence)
    (h_arg_7525 : initial_comparison_hypothesis)
    (h_arg_9552 : prime_residue_condition_of_congruence_1)
    (h_arg_11357 : residue_weight_bounds_of_mordell_bound) :
    prime_residue_property := by
  have finite_exp_of_residue_measure : mordell_prime_power_condition := h_arg_10144 hV hW hR
  have uniform_polynomial_criterion_of_affine_relations : prime_reduction_condition_1 := h_arg_14333 hV hW hR
  have weight_integral_prime_residue_condition_holds : mordell_prime_residue_condition := h_arg_5963 hV hW hR
  have modular_congruence_of_prime_reduction : modular_congruence_condition := h_arg_8298 hV hW hR uniform_polynomial_criterion_of_affine_relations
  have finite_condition_of_prime_reduction : local_test_eq_of_affine_relations := h_arg_2248 hV hW hR uniform_polynomial_criterion_of_affine_relations
  have residue_condition_of_interpolation : prime_weighted_distance_estimate := h_arg_1787 hV hW hR uniform_polynomial_criterion_of_affine_relations modular_congruence_of_prime_reduction finite_condition_of_prime_reduction
  have sharp_mordell_estimate : sharp_mordell_bound_1 := h_arg_7525 hV hW hR
  have residue_pair_value_2 : residue_mod_prime_condition := h_arg_9552 hV hW hR uniform_polynomial_criterion_of_affine_relations modular_congruence_of_prime_reduction
  have h_loc_15846 : residue_weight_bounds_1 := h_arg_11357 hV hW hR uniform_polynomial_criterion_of_affine_relations modular_congruence_of_prime_reduction finite_condition_of_prime_reduction weight_integral_prime_residue_condition_holds sharp_mordell_estimate residue_pair_value_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem modular_generating_condition_of_reduction (hV : residue_measure_condition_3) (hW : prime_residue_condition_7) (hR : prime_residue_class_condition_1) (hF : prime_residue_property)
    (h_arg_3254 : initial_reduction_hypothesis) : modular_generating_condition :=
  h_arg_3254 hV hW hR hF

end w_arith.E.ResidueIndices
