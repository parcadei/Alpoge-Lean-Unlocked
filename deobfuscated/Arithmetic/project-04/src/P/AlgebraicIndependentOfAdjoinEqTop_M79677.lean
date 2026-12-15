import Mathlib
set_option autoImplicit false
namespace UniformPoints_1.FiniteBound.C
def ex : ℕ → ℕ
  | 0 => 108
  | n + 1 => 2 * ex n + 12 * n ^ 2 + 84 * n + 148
theorem ex_sum_le_sum (n : ℕ) : 4 * (n + 3) ^ 3 + ∑ d ∈ Finset.range n, ex d = ex n := by
  induction n with
  | zero => rfl
  | succ n i =>
    rw [Finset.sum_range_succ, ex]
    nlinarith
theorem conjugate_product_equations (n : ℕ) : 2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, 2 ^ ex d = 2 ^ ex n := by rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ex_sum_le_sum]
theorem exceptional_mono_2 : Monotone fun n => 2 ^ ex n := monotone_nat_of_le_succ fun n => Nat.pow_le_pow_right two_pos (by rw [ex]; omega)
theorem ex_le_exp_mul (n : ℕ) : 2 ^ ex n ≤ 2 ^ 2 ^ (n + 10) := by
  have : ex n + (12 * n ^ 2 + 108 * n + 268) ≤ 2 ^ (n + 10) := by
    induction n with
    | zero => norm_num [ex]
    | succ n i =>
      rw [ex, add_right_comm n, pow_succ 2]
      nlinarith
  exact Nat.pow_le_pow_right two_pos (le_of_add_le_left this)
theorem algebraic_independent_of_adjoin_eq_top {p : ℕ → ℕ → Prop} (h : ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, p d (b d)) → p n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)) (n : ℕ) : p n (2 ^ ex n) := by
  induction n using Nat.strong_induction_on with
  | _ n i => exact conjugate_product_equations n ▸ h n _ exceptional_mono_2 (Nat.two_pow_pos _) i
end UniformPoints_1.FiniteBound.C
