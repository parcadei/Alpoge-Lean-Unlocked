import P.NumberFieldPolynomialProperty_M87160

section

namespace ExplicitBounds_1.ArithmeticGrowth

private theorem recursive_degree_bound_mono_2 {l M M' : ℕ} (hM : M ≤ M') :
    w_arith.ConstantTuple_1.quadratic_update_recursive_bound l M ≤ w_arith.ConstantTuple_1.quadratic_update_recursive_bound l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem monotone_recursive_degree_bound (M : ℕ) : Monotone fun l => w_arith.ConstantTuple_1.quadratic_update_recursive_bound l M :=
  monotone_nat_of_le_succ fun l =>
    (recursive_degree_bound_mono_2 (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem recursive_degree_bound_step {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    w_arith.ConstantTuple_1.quadratic_update_recursive_bound l M ≤ w_arith.ConstantTuple_1.quadratic_update_recursive_bound l' M' :=
  (recursive_degree_bound_mono_2 hM).trans (monotone_recursive_degree_bound M' hl)

theorem recursive_degree_bound_le_pow (l M : ℕ) : w_arith.ConstantTuple_1.quadratic_update_recursive_bound l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc w_arith.ConstantTuple_1.quadratic_update_recursive_bound (l + 1) M = 2 * M + w_arith.ConstantTuple_1.quadratic_update_recursive_bound l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end ExplicitBounds_1.ArithmeticGrowth
