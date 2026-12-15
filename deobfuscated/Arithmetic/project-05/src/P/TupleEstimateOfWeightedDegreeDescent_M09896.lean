module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition

theorem tuple_estimate_of_weighted_degree_descent (h_arg_10890 : polynomial_substitution_condition_3) (h_arg_8592 : null_membership_of_filtered_product_conditions) (h_arg_5862 : negligible_height_homogeneous_relation)
    (h_arg_12601 : polynomial_coordinate_hypothesis_1) (h_arg_13648 : matrix_image_polynomial_specialization_condition) (h_loc_2306 : weighted_degree_descent) : arithmetic_coeff_condition :=
  h_arg_10890 h_arg_8592 h_arg_5862 h_arg_12601 h_arg_13648 h_loc_2306

theorem polynomial_estimate_of_uniform_tuple_bound (h_arg_10890 : polynomial_growth_condition_5) (h_loc_122 : arithmetic_parameters_of_finite_height) (h_loc_18302 : polynomial_coordinate_conclusion) (h_le_1859 : witt_weight_filtration_membership)
    (h_loc_2886 : multivariate_polynomial_condition_1) (h_arg_318 : ParameterFamilyControl) (h_loc_15176 : polynomial_evaluation_condition_5) (h_arg_13648 : matrix_image_polynomial_specialization_condition) (h_arg_4389 : polynomial_growth_principle) : polynomial_reduction_condition_8 :=
  h_arg_10890 h_loc_122 h_loc_18302 h_le_1859 h_loc_2886 h_arg_318 h_loc_15176 h_arg_13648 h_arg_4389

theorem ideal_parameter_bound_iff_uniform_parameters : ideal_parameter_bound ↔ ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k → ∃ κ, ∀ m, ∃ J₀ Q : ℕ, finite_height_parameters α β σ φ n k κ m J₀ Q := Iff.rfl

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
