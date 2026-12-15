import P.CompositeArithmeticBound_M93886
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

theorem linear_independence_of_combined_bounds {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : linear_form_family_bound_spec A)
    (hP : finite_family_bound_condition C) (h_le_5949 : number_field_finite_family_condition_3) (hNe : number_field_finite_family_bound) (h_loc_9366 : list_height_and_log_norm_bounds) :
    effective_independence_condition (composite_arithmetic_bound A C) := by
  intro n q d t hn K _ _ hd L hgen x hx h_loc_18716 h_loc_15676
  obtain ⟨h_lt_325, hD0, _, hLr⟩ := h_loc_9366 K n q L ∅
  have h_le_2763 : 1 ≤ log_height_linear_family L := by simp only [log_height_linear_family]; linarith
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have analytic_geometry : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have complex_structure_intertwine_map : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ composite_arithmetic_bound A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ composite_arithmetic_bound A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at complex_structure_intertwine_map
  have harnack_imaginary_part : (1 : ℝ) ≤ composite_arithmetic_bound A C n q d t := by nlinarith
  have hpos : 0 ≤ (composite_arithmetic_bound A C n q d t : ℝ) * log_height_linear_family L := by positivity
  have hx0 : 0 ≤ affineHeight_1 x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have trace_bound_of_entry_bounds := h_le_5949 K n q L x
  by_cases hq : q ≤ n
  · have module_condition_of_extension : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * affineHeight_1 x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have h_le_3234 : listHeight_1 L ≤ (composite_arithmetic_bound A C n q d t : ℝ) * log_height_linear_family L := by
    have : listHeight_1 L ≤ log_height_linear_family L := by simp only [log_height_linear_family]; linarith
    nlinarith
  have h_le_2899 : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    h_loc_18716 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans h_le_3234)
  obtain ⟨T, h_loc_6440, arithmetic_parameter_bound_3, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx h_le_2899
  have h_loc_8034 : (A n q d (2 * t + 1) : ℝ) * log_height_linear_family L ≤ (composite_arithmetic_bound A C n q d t : ℝ) * log_height_linear_family L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have h_loc_12147 : ∀ y : Fin n → K, y ≠ 0 → affineHeight_1 y ≤ (A n q d (2 * t + 1) : ℝ) * log_height_linear_family L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => h_loc_18716 y hy (h.trans h_loc_8034)
  have h_loc_13464 : (A n q d (2 * t + 1) : ℝ) * log_height_linear_family L < affineHeight_1 x := lt_of_le_of_lt h_loc_8034 h_loc_15676
  have key := hS n q d (2 * t + 1) hn K hd L x hx h_loc_12147 h_loc_13464 T h_loc_6440 arithmetic_parameter_bound_3 hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have h_le_3895 : (C n q : ℝ) * log_height_linear_family L * (2 * ((t : ℝ) + 1)) ≤ affineHeight_1 x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * log_height_linear_family L ≤ (composite_arithmetic_bound A C n q d t : ℝ) * log_height_linear_family L :=
      mul_le_mul_of_nonneg_right complex_structure_intertwine_map (by linarith)
    nlinarith
  have h_loc_21797 : (C n q : ℝ) * log_height_linear_family L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * affineHeight_1 x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact h_le_3895
  nlinarith

end ExplicitBounds_1.EffectiveSubspace_1
