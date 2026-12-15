module
public import P.PairedIntegralsEqDiagonal_M70680
public import P.HeightInvariantUnderFieldAut_M52888

public section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Height Module AbcStatement_1

variable {F : Type} [Field F] [NumberField F]


theorem height_alg_equiv (τ : F ≃ₐ[ℚ] F) (x : F) : ht (τ x) = ht x := height_invariant_under_field_aut F τ x

theorem finrank_cast_pos_2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_cast_pos_2.le

theorem height_axioms_inv (x : F) : ht x⁻¹ = ht x := by simp only [ht, logHeight₁_inv]

theorem height_neg (x : F) : ht (-x) = ht x := by simp only [ht, logHeight₁_neg]

theorem height_singleton_le : ht (1 : F) = 0 := by simp [ht]

theorem height_mul_le_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_cast_pos_2.le

theorem height_div_le_2 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← height_axioms_inv y]
  exact height_mul_le_2 x y⁻¹

theorem ht_add_le (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have h := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := finrank_cast_pos_2 (F := F)
  rw [ht, ht, ht, ← add_div, div_add' _ _ _ hd.ne']
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem height_sub_le_1 (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← height_neg y]
  exact ht_add_le x (-y)

theorem mul_height_eq_exp_height (x : F) : mulHeight₁ x = Real.exp (finrank ℚ F * ht x) := by
  rw [ht, mul_div_cancel₀ _ finrank_cast_pos_2.ne', logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (mulHeight₁_pos x)]

end Corollaries_1.ArithmeticHeights_1
