module
public import P.AddLePowAddSucc_M85490

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

def combined_effective_bound (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38_1 (kappa37_1 complex_transform_condition C₃ h_arg_1109) C₃ C₇ Cₛ h_arg_10363

def aggregate_estimate (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 h_arg_10713 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  add_le_pow_add_succ (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363) h_arg_10713

theorem arithmetic_bound_of_matrix_estimates {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 : ℕ → ℕ}
    (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_value_condition_41) (h_arg_12345 : global_abs_bound) (h₁ : linear_forms_place_witness_condition) (h₃ : absolute_value_bound_condition_3 C₃)
    (h₄ : ternary_uniform_bound_condition h_arg_1109) (hCB : absolute_value_height_condition_7) (h_loc_17611 : number_field_height_condition_6) (h_loc_16229 : archimedean_bound_condition_1)
    (h_le_6042 : absolute_height_hypothesis_2) (h₇ : plucker_coordinate_span_principle C₇) (h_loc_1282 : uniform_absolute_value_condition_1) (hN : number_field_norm_condition_1) (hS : arithmetic_bound_function_condition Cₛ)
    (hP : uniform_height_bound_3 h_arg_10363) : effective_subspace_bound_2 (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363) :=
  h_arg_12345 _ C₃ C₇ Cₛ h_arg_10363 h₁ h₃ h₇ h_loc_1282 hN hS hP (h_le_527 complex_transform_condition C₃ h_arg_1109 hH h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042)

theorem combined_finite_set_bound {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 h_arg_10713 : ℕ → ℕ}
    (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_value_condition_41) (h_arg_12345 : global_abs_bound) (h₁ : linear_forms_place_witness_condition) (h₃ : absolute_value_bound_condition_3 C₃)
    (h₄ : ternary_uniform_bound_condition h_arg_1109) (hCB : absolute_value_height_condition_7) (h_loc_17611 : number_field_height_condition_6) (h_loc_16229 : archimedean_bound_condition_1)
    (h_le_6042 : absolute_height_hypothesis_2) (h₇ : plucker_coordinate_span_principle C₇) (h_loc_1282 : uniform_absolute_value_condition_1) (hN : number_field_norm_condition_1) (hS : arithmetic_bound_function_condition Cₛ)
    (hP : uniform_height_bound_3 h_arg_10363) (hQ : absolute_value_transfer_condition) (hG : exists_galois_extension_with_discr_bound h_arg_10713) (hB : residue_action_condition_2)
    (hGH : affine_height_invariant_under_aut) (hT : uniform_absolute_value_condition) : effective_subspace_bound (aggregate_estimate complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 h_arg_10713) :=
  hQ _ h_arg_10713 (arithmetic_bound_of_matrix_estimates hH h_le_527 h_arg_12345 h₁ h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042 h₇ h_loc_1282 hN hS hP) hG hB hGH hT

theorem arithmetic_bounds_of_matrix_estimates {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_arg_10363 : ℕ → ℕ} (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_value_condition_41) (h_arg_12345 : global_abs_bound) (h₁ : linear_forms_place_witness_condition)
    (h₃ : absolute_value_bound_condition_3 C₃) (h₄ : ternary_uniform_bound_condition h_arg_1109) (hCB : absolute_value_height_condition_7) (h_loc_17611 : number_field_height_condition_6)
    (h_loc_16229 : archimedean_bound_condition_1) (h_le_6042 : absolute_height_hypothesis_2) (h₇ : plucker_coordinate_span_principle C₇) (h_loc_1282 : uniform_absolute_value_condition_1) (hN : number_field_norm_condition_1)
    (hS : arithmetic_bound_function_condition Cₛ) (hP : uniform_height_bound_3 h_arg_10363) : exists_effective_subspace_bound_of_two_le := fun n R d t hn =>
  ⟨_, arithmetic_bound_of_matrix_estimates hH h_le_527 h_arg_12345 h₁ h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042 h₇ h_loc_1282 hN hS hP n R d t hn⟩

end w_arith.Roth_1.Subspace_1
