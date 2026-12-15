module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

private theorem fib_quadratic_identity (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem natural_bound_holds_1 : uniform_prime_estimate_1 := fun n => by
  linear_combination 4 * fib_quadratic_identity n

end Corollaries_1
