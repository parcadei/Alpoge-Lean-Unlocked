module
public import P.PrimeCutoff_M60889
public import P.ConsecutiveProductRadicalBound_M88652

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

def prime_family_step (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def prime_degree_bound (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def prime_index_bound (k : ℕ) : ℕ := 2 * prime_degree_bound k ^ k + 5 * (1200 * k) ^ k

def no_small_prime_square_divisor (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def prime_selection_condition_1 (z g m : ℕ) : Prop :=
  no_small_prime_square_divisor z m ∧ no_small_prime_square_divisor z (m + g) ∧
    ∀ i : ℕ, 1 ≤ i → i < g → ¬ no_small_prime_square_divisor z (m + i)

def prime_index_bound_1 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def prime_index_affine_step_bound (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * prime_index_bound (a + 2)) * (j + 1) + 1

def prime_iteration_bound (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * prime_family_step c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (prime_index_affine_step_bound a j + 1),
      prime_index_bound_1 g (2 * (j + 1) * prime_index_affine_step_bound a j ^ (a + 1))

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
