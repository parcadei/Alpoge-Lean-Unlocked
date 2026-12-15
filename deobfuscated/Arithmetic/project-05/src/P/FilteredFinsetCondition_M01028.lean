module
public import P.EffectivePrimeSquareSelection_M32268
public import P.PeriodicCountError_M04600

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open Filter Topology

def filtered_finset_condition : Prop := ∀ m : ℕ, 1 ≤ m → 1 ≤ prime_cutoff_1 m ∧ prime_cutoff_1 m ≤ m

def filter_cardinality_condition : Prop := prime_count_condition_3 → filtered_finset_condition

def finite_filter_bound : Prop :=
  ∀ (A : ℝ) (G N : ℕ),
    prime_sum_bound_2 A N =
      (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
          ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ)) / N +
        (∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < prime_cutoff_1 m, (prime_cutoff_1 m : ℝ) ^ A) / N

def squarefree_gap_tail_decomposition : Prop := squarefree_mean_formula → filtered_finset_condition → finite_filter_bound

def filter_bound_function (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ G N : ℕ, 1 ≤ G →
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < prime_cutoff_1 m, (prime_cutoff_1 m : ℝ) ^ A ≤
      (prime_family_step c (a + 2) : ℝ) ^ (a + 1) +
        2 ^ (a + 3) * (2 * (prime_index_bound (a + 2) : ℝ)) * N / G

def squarefree_gap_tail_bound : Prop :=
  ∀ c : ℕ → ℕ → ℕ, uniform_prime_count_condition c → finite_prime_set_condition_1 → filtered_finset_condition → finite_prime_set_condition →
    filter_bound_function c

def finite_count_condition_1 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ j N N' : ℕ, prime_iteration_bound c a j ≤ N →
    prime_iteration_bound c a j ≤ N' → |prime_sum_bound_2 A N - prime_sum_bound_2 A N'| ≤ 1 / ((j : ℝ) + 1)

def squarefree_gap_average_convergence : Prop :=
  ∀ c : ℕ → ℕ → ℕ, finite_filter_bound → filter_bound_function c → real_estimate_condition_1 → finite_count_condition_1 c

def filtered_count_condition : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℕ → ℕ),
    (∀ j N N' : ℕ, M j ≤ N → M j ≤ N' → |u N - u N'| ≤ 1 / ((j : ℝ) + 1)) →
      ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ j N : ℕ, M j ≤ N → |u N - L| ≤ 1 / ((j : ℝ) + 1)

def asymptotic_count_condition : Prop :=
  ∀ c : ℕ → ℕ → ℕ, Computable₂ c → Computable₂ (prime_iteration_bound c)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
