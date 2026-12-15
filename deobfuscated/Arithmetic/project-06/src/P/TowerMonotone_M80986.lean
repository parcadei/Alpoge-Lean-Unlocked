import P.ResidueCongrMul_M48751
import P.CollapseDualNumbers_M51621

namespace w_arith.V.number_field_polynomial_2.number_field_valuation_comparison_2
open AbcStatement_1 (tower_1)

theorem add_le_double_exp_succ (h k x : ℕ) : tower_1 (h + k) x = tower_1 h (tower_1 k x) := by
  induction h with
  | zero => simp [AbcStatement_1.tower_1]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement_1.tower_1, ih, AbcStatement_1.tower_1]

theorem tower_monotone (h : ℕ) : Monotone (tower_1 h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

theorem self_le_tower (h x : ℕ) : x ≤ tower_1 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

def polynomial_dimension_bound (g : ℕ) : ℕ := g + 1 + submodule_dimension_bound_of_span (g + 1) 1 + submodule_dimension_bound_of_span (g + 1) 2

theorem uni_113 {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (polynomial_dimension_bound g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have abv_100 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [polynomial_dimension_bound, submodule_dimension_bound_of_span, pow_one]
  nlinarith

theorem growth_le_arithmetic_dimension {g d : ℕ} (hd : d ≤ g) : degree_growth_bound (g + d) (2 ^ polynomial_dimension_bound g) ≤ arithmetic_dimension_bound g := by
  have he := uni_113 hd
  unfold degree_growth_bound arithmetic_dimension_bound
  rw [show (5 : ℕ) = 4 + 1 from rfl, add_le_double_exp_succ]
  refine tower_monotone 4 ?_
  have hb : (2 ^ polynomial_dimension_bound g + 1) ^ 4 ≤ 2 ^ (4 * (polynomial_dimension_bound g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := polynomial_dimension_bound g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ polynomial_dimension_bound g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (polynomial_dimension_bound g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (polynomial_dimension_bound g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = tower_1 1 (10 ^ 8 * (g + 1) ^ 3) := rfl

theorem polynomial_size_le_arithmetic_dimension (g : ℕ) : size (polynomial_dimension_bound g) ≤ arithmetic_dimension_bound g := by
  have he := uni_113 (le_refl g)
  unfold arithmetic_dimension_bound
  rw [show (5 : ℕ) = 2 + 3 from rfl, add_le_double_exp_succ]
  refine tower_monotone 2 ?_
  exact (show polynomial_dimension_bound g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (self_le_tower 3 _)

theorem size_polynomial_dimension_bound_gt (g : ℕ) : g < size (polynomial_dimension_bound g) :=
  (show g < polynomial_dimension_bound g by unfold polynomial_dimension_bound; omega).trans_le (one_add_sum_pos_and_ge _)

end w_arith.V.number_field_polynomial_2.number_field_valuation_comparison_2
