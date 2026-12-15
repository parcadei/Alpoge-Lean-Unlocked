module
public import P.MatrixDimensionBound_M19196

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

def kappa39_1 (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 C₇ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38_1 (kappa37_1 complex_transform_condition C₃ h_arg_1109) C₃ C₇ (fun _ _ _ => 0) h_arg_10363 n (n + 1) d t

theorem combined_independence_bound_of_fueter_polya {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 : ℕ → ℕ}
    (hH : fueter_polya_bound_spec complex_transform_condition) (hG : arithmetic_matrix_condition_5) (hE : combined_independence_bound_criterion)
    (h1 : linear_forms_place_witness_condition) (h3 : absolute_value_bound_condition_3 C₃) (he : ternary_uniform_bound_condition h_arg_1109) (hcb : absolute_value_height_condition_7) (hdm : number_field_height_condition_6)
    (hdu : archimedean_bound_condition_1) (hw : absolute_height_hypothesis_2) (h7 : plucker_coordinate_span_principle C₇) (h_loc_1577 : number_field_submodule_condition) (hn : number_field_norm_condition_1)
    (hs : arithmetic_bound_function_condition Cₛ) (hp : uniform_height_bound_3 h_arg_10363) : combined_independence_bound (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363) matrix_dimension_bound_2 :=
  hE _ C₃ C₇ Cₛ h_arg_10363 h1 h3 h7 h_loc_1577 hn hs hp (hG complex_transform_condition C₃ h_arg_1109 hH h3 he hcb hdm hdu hw)

theorem linear_bound_max {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : combined_independence_bound A B)
    (hF : integral_field_condition_1) : linear_form_family_bound_spec fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T h_loc_6440 arithmetic_parameter_bound_3 h_le_5518
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have h_lt_325 : 0 ≤ listHeight_1 L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have h_le_8298 : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have h_le_1496 : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight_1 L ≤ log_height_linear_family L := by unfold log_height_linear_family; linarith
  have h_le_3732 : 0 ≤ log_height_linear_family L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 h_mem_824 => hy y hy0 ?_) ?_ T h_loc_6440 arithmetic_parameter_bound_3 h_le_5518
  · calc affineHeight_1 y ≤ (B n : ℝ) * (1 + listHeight_1 L) := h_mem_824
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * log_height_linear_family L :=
        mul_le_mul h_le_1496 hh (by linarith) (hB0.trans h_le_1496)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_le_8298 h_le_3732) hA

theorem height_bound_of_matrix_estimates {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 : ℕ → ℕ}
    (hH : fueter_polya_bound_spec complex_transform_condition) (hG : arithmetic_matrix_condition_5) (hE : combined_independence_bound_criterion)
    (h1 : linear_forms_place_witness_condition) (h3 : absolute_value_bound_condition_3 C₃) (he : ternary_uniform_bound_condition h_arg_1109) (hcb : absolute_value_height_condition_7) (hdm : number_field_height_condition_6)
    (hdu : archimedean_bound_condition_1) (hw : absolute_height_hypothesis_2) (h7 : plucker_coordinate_span_principle C₇) (h_loc_1577 : number_field_submodule_condition) (hn : number_field_norm_condition_1)
    (hs : arithmetic_bound_function_condition Cₛ) (hp : uniform_height_bound_3 h_arg_10363) (hF : integral_field_condition_1) :
    linear_form_family_bound_spec fun n R d t => max (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 n R d t) (matrix_dimension_bound_2 n) :=
  linear_bound_max
    (combined_independence_bound_of_fueter_polya hH hG hE h1 h3 he hcb hdm hdu hw h7 h_loc_1577 hn hs hp) hF

theorem fueter_polya_bound_of_estimates {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ : ℕ → ℕ → ℕ → ℕ} {h_arg_10363 : ℕ → ℕ}
    (hH : fueter_polya_bound_spec complex_transform_condition) (hG : arithmetic_matrix_condition_5) (hE : linear_independence_bound_criterion)
    (h1 : linear_forms_place_witness_condition) (h3 : absolute_value_bound_condition_3 C₃) (he : ternary_uniform_bound_condition h_arg_1109) (hcb : absolute_value_height_condition_7) (hdm : number_field_height_condition_6)
    (hdu : archimedean_bound_condition_1) (hw : absolute_height_hypothesis_2) (h7 : plucker_coordinate_span_principle C₇) (hp : uniform_height_bound_3 h_arg_10363)
    (hsub : arithmetic_matrix_condition) : linear_independence_bound_spec (kappa39_1 complex_transform_condition C₃ h_arg_1109 C₇ h_arg_10363) :=
  hE _ C₃ C₇ h_arg_10363 h1 h3 h7 hp (hG complex_transform_condition C₃ h_arg_1109 hH h3 he hcb hdm hdu hw) hsub

end w_arith.Roth_1.Subspace_1
