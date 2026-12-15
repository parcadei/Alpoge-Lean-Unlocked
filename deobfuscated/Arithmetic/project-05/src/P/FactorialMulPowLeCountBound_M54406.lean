module
public import P.CombinatorialBound_M18343

@[expose] public section

namespace Corollaries_1

private theorem pow_mul_factorial_le_progression_product {n : ℕ} (d : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, d ^ k * Nat.factorial k ≤ combinatorial_count_bound n d (k + 1)
  | 0 => by simp [combinatorial_count_bound]; omega
  | k + 1 => by
    have ih := pow_mul_factorial_le_progression_product d hn k
    have exists_square_parameter_configuration : (k + 1) * d ≤ n + (k + 1) * d := Nat.le_add_left _ _
    calc d ^ (k + 1) * Nat.factorial (k + 1) = (d ^ k * Nat.factorial k) * ((k + 1) * d) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ combinatorial_count_bound n d (k + 1) * (n + (k + 1) * d) := Nat.mul_le_mul ih exists_square_parameter_configuration
      _ = combinatorial_count_bound n d (k + 1 + 1) := by
          rw [combinatorial_count_bound, combinatorial_count_bound, Finset.prod_range_succ _ (k + 1)]

private theorem factorial_mul_central_binom_eq_prod (k : ℕ) :
    Nat.factorial k * Nat.centralBinom k = ∏ i ∈ Finset.range k, (k + 1 + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  have h1 : Nat.factorial k * (k + 1).ascFactorial k = Nat.factorial (2 * k) := by
    rw [Nat.factorial_mul_ascFactorial, two_mul]
  have h2 : Nat.centralBinom k * Nat.factorial k * Nat.factorial k = Nat.factorial (2 * k) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    rwa [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
  have hpos : 0 < Nat.factorial k := Nat.factorial_pos k
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, ← h2]
  ring

theorem factorial_mul_pow_le_count_bound {n : ℕ} (d k : ℕ) (hn : 0 < n) :
    d ^ (k - 1) * Nat.factorial (k - 1) ≤ combinatorial_count_bound n d k := by
  cases k with
  | zero => simp [combinatorial_count_bound]
  | succ k => simpa using pow_mul_factorial_le_progression_product d hn k

theorem factorial_mul_central_binom_le_count {n k : ℕ} (analytic_bound_of_normalizer_reduction : k < n) :
    Nat.factorial k * Nat.centralBinom k ≤ combinatorial_count_bound n 1 k := by
  rw [factorial_mul_central_binom_eq_prod, combinatorial_count_bound]
  exact Finset.prod_le_prod fun i _ => by omega

end Corollaries_1
