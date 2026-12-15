import P.FiniteIndexData_M55195

namespace w_arith.AllDegreesForm_1.height_bound_with_error
open NumberField Module

private theorem log_discriminant_nonneg_3 (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_add_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem number_field_extension_property_4 : number_field_extension_condition_5 := by
  intro F _ _
  have hd := one_le_one_add_log_finrank F
  have hD : 1 ≤ 1 + log_discriminant F := by linarith [log_discriminant_nonneg_3 F]
  refine ⟨by simp [number_field_bound, logarithmic_field_height], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold number_field_bound
    linarith [one_le_pow₀ (n := B) hd]
  · unfold recursive_complexity_bound number_field_bound
    ring
  · unfold number_field_bound
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end w_arith.AllDegreesForm_1.height_bound_with_error
