module
public import P.ComputablePair_M46888

@[expose] public section

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

namespace polynomial_size_growth_pow_bounds

theorem succ_le_two_pow_log_add_six (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end polynomial_size_growth_pow_bounds

theorem computability_condition_holds_2 : polynomial_size_growth_pow_bounds := by
  intro q
  have h := polynomial_size_growth_pow_bounds.succ_le_two_pow_log_add_six q
  unfold add_four polynomial_degree_growth_bound_1
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end w_arith.ridout_form_condition.ValuationOperatorBounds
