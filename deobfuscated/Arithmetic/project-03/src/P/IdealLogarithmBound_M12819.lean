module
public import P.NumberFieldHeight_M96927

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private lemma finrank_cast_pos (K : Type) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

theorem ideal_logarithm_bound : number_field_ideal_condition_52 := by
  intro hB K _ _ a b
  have hd := finrank_cast_pos K
  rw [hB.1 K (a * b), hB.1 K (a + b), hB.1 K a, hB.1 K b]
  constructor
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) hd.le
  · have h := Height.logHeight₁_add_le a b
    rw [totalWeight_eq_finrank K] at h
    calc Height.logHeight₁ (a + b) / (Module.finrank ℚ K : ℝ)
        ≤ ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ a + Height.logHeight₁ b) /
            (Module.finrank ℚ K : ℝ) := div_le_div_of_nonneg_right h hd.le
      _ = _ := by field_simp; ring

end w_arith.Roth_1.Subspace_1
