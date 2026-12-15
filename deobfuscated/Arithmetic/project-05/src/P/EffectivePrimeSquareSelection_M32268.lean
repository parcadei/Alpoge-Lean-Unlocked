module
public import P.PrimeFamilyStep_M66058

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

def prime_family_bound_2 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t m : ℕ, prime_family_step c k ≤ x → prime_degree_bound k ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def effective_prime_square_selection : Prop :=
  ∀ c : ℕ → ℕ → ℕ, consecutive_product_radical_bound c → large_prime_square_density → squarefree_radical_bound →
    dense_finset_interval_condition → exists_subset_prod_fourth_pow_le → prime_family_bound_2 c

def uniform_prime_family_bound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t : ℕ, prime_family_step c k ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      (prime_index_bound k : ℝ) * x / (t : ℝ) ^ k

def effective_gap_count_bound : Prop :=
  ∀ c : ℕ → ℕ → ℕ, prime_family_bound_2 c → prime_count_condition_3 → squarefree_gap_condition →
    finite_prime_set_condition → uniform_prime_family_bound c

def uniform_prime_count_condition (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | prime_family_step c k ≤ m ∧ m ≤ N ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      2 * (prime_index_bound k : ℝ) * N / (t : ℝ) ^ k

def finite_prime_configuration : Prop := ∀ c : ℕ → ℕ → ℕ, uniform_prime_family_bound c → uniform_prime_count_condition c

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
