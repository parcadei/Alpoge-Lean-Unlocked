import P.FrobeniusScalingOfPowMemSubring_M11475

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

theorem valuation_descent_of_local_data (little_o_of_matrix_mul : valuation_descent_condition) (canonical_theta_relation : ramification_subgroup_condition) (inj : intermediate_valuation_extension_condition) (con : TorsionPhasePermutation)
    (loc : valuation_subring_localization_spec) (algebraic_relation_of_cofinite_specializations : absolute_value_valuation_compatibility_1) (wedge_derivative_formula : valuation_stabilizer_condition) (h_loc_17920 : fixed_difference_frobenius_decomposition) (integral_coordinate_specialization : valuation_extension_condition_203)
    (ranked_height_criterion : intermediate_field_condition_25) (tan : Tangent_1) (polynomial_bound_of_canonical_heights : polynomial_system_elimination_condition) (cur : valuation_extension_condition_35) (exists_algebraic_theta_stabilizer : valuation_integrality_property) (exists_adic_lift_of_saturated : Lift)
    (exists_symmetric_coordinate_maps : affine_ratio_cover_point_coordinates) (gen : local_model_condition) (lan : lifted_basis_valuation_bound) (red : index_block_hypothesis_1) (lie_normalizer_reduction_bound : valuation_height_bound_2)
    (bas : bounded_polynomial_configuration) (tor : valuation_lifting_property) (h_arg_11606 : finite_geometric_torsion_of_open_immersion) (fib : valuation_comparison_condition_33) (law : valuation_descent_property)
    (witt_pair_kernel : locally_quasi_finite_of_finite_point_fibers) (top : local_valuation_condition) (h_arg_7164 : valuation_model_condition_1) : height_conjecture ∧ exists_unique_group_law :=
  have p := exists_algebraic_theta_stabilizer little_o_of_matrix_mul tan (cur polynomial_bound_of_canonical_heights)
  ⟨top bas p (fib p (lie_normalizer_reduction_bound (integral_coordinate_specialization algebraic_relation_of_cofinite_specializations (wedge_derivative_formula con loc) h_loc_17920) (ranked_height_criterion con loc) (cur polynomial_bound_of_canonical_heights) exists_symmetric_coordinate_maps (lan canonical_theta_relation exists_adic_lift_of_saturated (gen little_o_of_matrix_mul inj)) (red exists_adic_lift_of_saturated))
    (tor bas) h_arg_11606) (law bas) witt_pair_kernel, h_arg_7164 bas⟩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
