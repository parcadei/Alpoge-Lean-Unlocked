module
public import P.IntegerPrimeIndex_M48776

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

noncomputable def prime_count_bound_1 (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def prime_count_bound (n : ℕ) : ℕ := prime_count_bound_1 (n + 1) - prime_count_bound_1 n

noncomputable def prime_sum_bound_2 (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (prime_count_bound n : ℝ) ^ A) / N

def prime_level_bound_1 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def modify_ideal (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def prime_cutoff (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

end w_arith.FiniteIndexFilters
