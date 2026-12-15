import P.AddLePowAddSucc_M30141
section

namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
def combined_effective_bound (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38_1 (kappa37_1 complex_transform_condition C₃ h_arg_1109) C₃ C₇ Cₛ h_arg_10363

def aggregate_estimate (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 h_arg_10713 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  add_le_pow_add_succ (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363) h_arg_10713

theorem arithmetic_bound_of_matrix_estimates {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 : ℕ → ℕ}
    (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_bound_of_complex_transform_spec) (h_arg_12345 : effective_subspace_bound_of_height_bounds) (h₁ :
        exists_adelic_basis_of_local_frames) (h₃ : uniform_absolute_bound_condition C₃)
    (h₄ : uniform_height_estimate_1 h_arg_1109) (hCB : absolute_value_condition_8) (h_loc_17611 : archimedean_bound_hypothesis) (h_loc_16229 :
        absolute_value_bound_condition_7)
    (h_le_6042 : absolute_value_extension_condition_3) (h₇ : uniform_ternary_bound_spec C₇) (h_loc_1282 : linear_forms_subspace_bound) (hN :
        local_absolute_value_condition_1) (hS : uniform_height_bound_1 Cₛ)
    (hP : admissible_height_bound h_arg_10363) : effective_subspace_bound_2 (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363) :=
  h_arg_12345 _ C₃ C₇ Cₛ h_arg_10363 h₁ h₃ h₇ h_loc_1282 hN hS hP (h_le_527 complex_transform_condition C₃ h_arg_1109 hH h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042)

theorem combined_finite_set_bound {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 h_arg_10713 : ℕ → ℕ}
    (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_bound_of_complex_transform_spec) (h_arg_12345 : effective_subspace_bound_of_height_bounds) (h₁ :
        exists_adelic_basis_of_local_frames) (h₃ : uniform_absolute_bound_condition C₃)
    (h₄ : uniform_height_estimate_1 h_arg_1109) (hCB : absolute_value_condition_8) (h_loc_17611 : archimedean_bound_hypothesis) (h_loc_16229 :
        absolute_value_bound_condition_7)
    (h_le_6042 : absolute_value_extension_condition_3) (h₇ : uniform_ternary_bound_spec C₇) (h_loc_1282 : linear_forms_subspace_bound) (hN :
        local_absolute_value_condition_1) (hS : uniform_height_bound_1 Cₛ)
    (hP : admissible_height_bound h_arg_10363) (hQ : absolute_value_condition_81) (hG : galois_overfield_discriminant_bound h_arg_10713) (hB :
        affine_height_map_embedding)
    (hGH : affine_height_map_automorphism) (hT : number_field_place_bound_1) : effective_subspace_bound (aggregate_estimate complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363
        h_arg_10713) :=
  hQ _ h_arg_10713 (arithmetic_bound_of_matrix_estimates hH h_le_527 h_arg_12345 h₁ h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042 h₇ h_loc_1282 hN hS hP) hG hB hGH hT

end ExplicitBounds_1.EffectiveSubspace_1
