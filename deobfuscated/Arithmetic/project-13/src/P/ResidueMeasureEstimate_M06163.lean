import P.PrimeResidueOfResidueMeasure_M44110

namespace w_arith.E.SubmoduleLimitModel

theorem residue_measure_estimate_1 (hV : residue_measure_condition_3) (hW : prime_residue_condition_7)
    (h_arg_14264 : prime_residue_of_residue_measure)
    (h_arg_9415 : prime_congruence_of_residue_measure)
    (h_arg_4453 : terminal_condition)
    (h_loc_14069 : height_transfer_of_residue_measure)
    (h_arg_7415 : prime_residue_bound_of_residue_measure)
    (h_arg_2554 : initial_hypothesis_1)
    (h_arg_2221 : standing_hypothesis)
    (h_arg_1755 : prime_congruence_hypothesis_1)
    (h_arg_4304 : primary_condition)
    (h_arg_38 : secondary_condition)
    (h_arg_14653 : basic_assumption)
    (h_arg_181 : auxiliary_assumption)
    (h_arg_6472 : residue_distance_bound_of_permutation)
    (h_arg_13467 : modular_compatibility_condition)
    (h_arg_13659 : general_condition)
    (h_arg_12288 : local_hypothesis_1)
    (h_arg_9322 : global_hypothesis_1)
    (h_arg_995 : prime_divisibility_condition)
    (h_arg_10260 : coprimality_condition)
    (h_arg_10812 : residue_lifting_condition_1)
    (h_arg_10778 : residue_class_transfer_of_residue_measure)
    (h_arg_729 : prime_modulus_of_residue_measure)
    (h_arg_7892 : residue_class_of_residue_measure)
    (h_arg_4079 : modular_relation_of_residue_measure)
    (h_arg_10661 : residue_compatibility_of_weight_sum)
    (h_arg_3406 : modular_growth_of_residue_measure)
    (h_arg_1332 : prime_modulus_of_height_transfer_and_reduction)
    (h_arg_5751 : realization_condition_2)
    (h_arg_13724 : modular_bound_of_residue_measure)
    (h_arg_3881 : congruence_bound_condition)
    (h_arg_4582 : modular_solution_of_modulus_and_reduction)
    (h_loc_25090 : modular_counting_of_residue_hypotheses)
    (h_arg_598 : degree_bound_of_natural_scaling) :
    prime_residue_class_condition_1 := by
  have h_loc_9662 : siegel_family_of_coordinate_data := h_arg_14264 hV hW
  have h_loc_85 : siegel_family_update_pair := h_arg_9415 hV hW
  have h_loc_11265 : siegel_family_matrix_transform := h_arg_4453 hV hW
  have transfer : HeightTransfer_1 := h_loc_14069 hV hW
  have h_loc_14544 : height_transfer_prime_residue_bound := h_arg_7415 hV hW
  have prime_modular_theorem : zeta_distance_and_bilinear_identities := h_arg_2554 hV hW
  have prime_congruence_condition_holds_4 : valued_derivation_sq_bound := h_arg_2221 hV hW
  have paired_weight_condition_holds : paired_weight_condition_1 := h_arg_1755 hV hW
  have compatible_field_section_one : prime_power_coordinate_dist_bound := h_arg_4304 hV hW h_loc_14544 paired_weight_condition_holds
  have h_loc_12960 : exists_bounded_backward_orbit_witness := h_arg_38 hV hW transfer h_loc_14544 paired_weight_condition_holds compatible_field_section_one
  have finite_type_theorem : modular_action_condition := h_arg_14653 hV hW
  have residue_class_condition_of_local_data : backward_orbit_bound_pointwise_transfer := h_arg_181 hV hW
  have h_loc_18347 : prime_residue_condition_33 := h_arg_6472 hV hW
  have h_loc_14841 : backward_orbit_bound_permute := h_arg_13467 hV hW h_loc_18347
  have finite_property_of_residue_measure : prime_residue_condition_50 := h_arg_13659 hV hW
  have finite_type_estimate_2 : prime_residue_bound_13 := h_arg_12288 hV hW
  have finite_type_comparison_1 : prime_residue_hypothesis_4 := h_arg_9322 hV hW
  have h_loc_17146 : backward_orbit_bound_of_composition := h_arg_995 hV hW
  have weight_sum_estimate_of_height_transfer : weight_sum_estimate := h_arg_10260 hV hW transfer
  have finite_bound_of_height_transfer : modular_relation_condition_3 := h_arg_10812 hV hW transfer
  have h_loc_18480 : periodic_submodule_parameter_transfer := h_arg_10778 hV hW residue_class_condition_of_local_data
  have h_loc_15496 : periodic_submodule_zero_extension := h_arg_729 hV hW
  have h_loc_12079 : residue_class_condition_9 := h_arg_7892 hV hW
  have h_loc_10568 : periodic_submodule_integer_scaling := h_arg_4079 hV hW
  have h_loc_21854 : residue_compatibility_condition := h_arg_10661 hV hW weight_sum_estimate_of_height_transfer
  have h_loc_3369 : modular_growth_condition_1 := h_arg_3406 hV hW
  have h_loc_766 : prime_modulus_condition_2 := h_arg_1332 hV hW transfer prime_modular_theorem finite_bound_of_height_transfer
  have h_loc_17083 : modular_reduction_condition_2 := h_arg_5751 hV hW prime_modular_theorem
  have h_loc_2088 : modular_bound_condition := h_arg_13724 hV hW
  have prime_congruence_2 : backward_orbit_bound_map := h_arg_3881 hV hW
  have h_loc_22809 : modular_solution_condition := h_arg_4582 hV hW h_loc_766 h_loc_17083
  have filtration_and_degree_permute : modular_counting_condition := h_loc_25090 hV hW
  have prime_modular_estimate_3 : prime_congruence_condition_10 := h_arg_598 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem derivative_support_and_expansion_of_residue (hV : residue_measure_condition_3) (hW : prime_residue_condition_7) (hR : prime_residue_class_condition_1) (h_arg_3311 : derivative_support_of_prime_residue)
    (h_arg_13013 : conclusion_condition_1) :
    derivative_support_and_expansion :=
  ⟨h_arg_3311 hV hW hR, h_arg_13013 hV hW hR⟩

end w_arith.E.SubmoduleLimitModel
