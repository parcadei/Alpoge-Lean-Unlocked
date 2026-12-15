import P.RecursiveBoundWithFourfoldIterate_M63639

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

private theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem number_field_log_condition_holds_1 : height_threshold_of_radical_gap := by
  intro F _ _ n x₀ Y h_mem_1528 wed_100
  have hS : 0 ≤ logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (logarithmic_radical_nonneg x₀) (div_nonneg (log_abs_number_field_discr_nonneg_1 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold exists_large_parameter_threshold log_discriminant
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end w_arith.FixedDegree_1
