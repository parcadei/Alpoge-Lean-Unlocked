module
public import P.FgAdjoinAndIsTranscendenceBasis_M20457

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module AbcStatement_1

section Helpers
variable {F : Type} [Field F] [NumberField F]

private theorem finrank_rat_pos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private theorem ht_one : ht (1 : F) = 0 := by rw [ht, logHeight₁_one, zero_div]

private theorem ht_add_le_add_log_two_1 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_rat_pos (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log 2) (finrank ℚ F : ℝ)]

private theorem height_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_rat_pos.le

private theorem height_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (height_mul_le x y⁻¹).trans ?_
  simp only [ht, logHeight₁_inv, le_refl]

private theorem ht_nat_cast_le_mul_log_two (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht, logHeight₁_zero, zero_div, le_refl]
  | succ n ih =>
    have h := ht_add_le_add_log_two_1 (n : F) 1
    rw [ht_one] at h
    push_cast
    linarith

private theorem height_pow_le_1 (x : F) (n : ℕ) :
    ht (x ^ n) ≤ n * ht x := by
  induction n with
  | zero => simp only [pow_zero, ht_one, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    rw [pow_succ]
    have h := height_mul_le (x ^ n) x
    push_cast
    linarith

end Helpers

theorem coordinate_height_le_1 {F : Type} [Field F] [NumberField F] (a b c x y : F) :
    ∑ j, ht (five_coefficients a b c j) + ∑ l, ht (five_coordinates_2 a x y l) ≤
      5 * ht a + 3 * ht b + ht c + 4 * ht x + 2 * ht y + 50 := by
  simp only [Fin.sum_univ_five, Fintype.sum_sum_type, Fin.sum_univ_four, Finset.univ_unique,
    Finset.sum_singleton, five_coefficients, five_coordinates_2, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  have abv_100 : ht (6 : F) ≤ 6 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 6
  have h4 : ht (4 : F) ≤ 4 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 4
  have h_loc_8971 : ht (27 : F) ≤ 27 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 27
  have h3 : ht (3 : F) ≤ 3 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 3
  have h2 : ht (2 : F) ≤ 2 * Real.log 2 := by exact_mod_cast ht_nat_cast_le_mul_log_two (F := F) 2
  have analytic_germ_condition_holds := height_pow_le_1 a 3
  have hb2 := height_pow_le_1 b 2
  have hx2 := height_pow_le_1 x 2
  have e1 := ht_add_le_add_log_two_1 (4 * a ^ 3) (27 * b ^ 2)
  have e2 := height_mul_le (4 : F) (a ^ 3)
  have spe_100 := height_mul_le (27 : F) (b ^ 2)
  have f1 := height_div_le (3 * x ^ 2 + a) 2
  have f2 := ht_add_le_add_log_two_1 (3 * x ^ 2) a
  have map_ring_bifiltration_exp_mul_exp := height_mul_le (3 : F) (x ^ 2)
  have g1 := ht_add_le_add_log_two_1 x 1
  have g2 := ht_add_le_add_log_two_1 y 1
  rw [ht_one] at g1 g2
  have hl := Real.log_two_lt_d9
  push_cast at analytic_germ_condition_holds hb2 hx2
  linarith

end Corollaries_1.Integral
