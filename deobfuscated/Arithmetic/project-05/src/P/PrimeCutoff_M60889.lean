module
public import P.PowerfulPartMulRadicalSqBound_M81656

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1 Filter Topology

def prime_factor_count_condition_1 : Prop := ∀ A : ℝ, 0 < A → ∃ L : ℝ, Tendsto (prime_sum_bound_2 A) atTop (𝓝 L)

noncomputable def prime_cutoff_1 (m : ℕ) : ℕ := sInf {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}

def finite_prime_set_condition_1 : Prop :=
  ∀ m g : ℕ, 1 ≤ g →
    (prime_cutoff_1 m = g ↔ Squarefree (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ Squarefree (m + i))

def squarefree_mean_formula : Prop :=
  ∀ (A : ℝ) (N : ℕ),
    prime_sum_bound_2 A N = (∑ m ∈ Finset.Icc 1 N with Squarefree m, (prime_cutoff_1 m : ℝ) ^ A) / N

def large_prime_square_density : Prop :=
  ∀ y t : ℕ, 1 ≤ t → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (y + i)) →
    (t : ℝ) ≤ 7 * ({i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ y + i}.ncard : ℝ)

def squarefree_radical_bound : Prop :=
  ∀ M q : ℕ, 0 < M → Squarefree q → q ^ 2 ∣ M → q * naturalRadical_1 M ≤ M

def prime_count_condition_3 : Prop :=
  ∀ m t : ℕ, 1 ≤ m → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) → t < m

def dense_finset_interval_condition : Prop :=
  ∀ (J t : ℕ) (S : Finset ℕ), 1 ≤ J → J ^ 2 ≤ t → (∀ i ∈ S, 1 ≤ i ∧ i ≤ t) → (t : ℝ) ≤ 7 * S.card →
    ∃ b : ℕ, b + J ≤ t ∧ (J : ℝ) / 7 - 1 ≤ ((S.filter (fun i => b < i ∧ i ≤ b + J)).card : ℝ)

def exists_subset_prod_fourth_pow_le : Prop :=
  ∀ (s : Finset ℕ) (k : ℕ), 4 * k ≤ s.card → (∀ p ∈ s, 1 ≤ p) →
    ∃ u ⊆ s, u.card = k ∧ (∏ p ∈ u, p) ^ 4 ≤ ∏ p ∈ s, p

def finite_prime_condition_29 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ x₀ t₀ : ℕ, ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def exists_distinct_prime_square_divisors : Prop :=
  large_prime_square_density → squarefree_radical_bound → finite_set_condition_16 → dense_finset_interval_condition →
    exists_subset_prod_fourth_pow_le → finite_prime_condition_29

def squarefree_gap_condition : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ) (x L : ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ({n : ℕ | x ≤ n ∧ n ≤ x + L ∧ ∀ i, p i ^ 2 ∣ n + a i}.ncard : ℝ) ≤
      (L + 1) / ((∏ i, p i ^ 2 : ℕ) : ℝ) + 1

def finite_prime_set_condition : Prop :=
  ∀ y : ℝ, 1 ≤ y → ∀ T : Finset ℕ, (∀ m ∈ T, y < m) → ∑ m ∈ T, 1 / (m : ℝ) ^ 2 ≤ 2 / y

def prime_set_bound_5 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x t : ℕ, x₀ ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * x / (t : ℝ) ^ k

def squarefree_gap_count_bound_1 : Prop :=
  finite_prime_condition_29 → prime_count_condition_3 → squarefree_gap_condition → finite_prime_set_condition → prime_set_bound_5

def prime_count_condition : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | x₀ ≤ m ∧ m ≤ N ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * N / (t : ℝ) ^ k

def prime_count_of_prime_set_bound : Prop := prime_set_bound_5 → prime_count_condition

def finite_prime_product_condition : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) →
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop
      (𝓝 (({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q))

def prime_factor_distribution_condition : Prop :=
  ∀ P : ℕ → Prop, (∀ η : ℝ, 0 < η → ∃ (Q : ℕ → Prop) (δ : ℝ),
      Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ) / N) atTop (𝓝 δ) ∧
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ (P m ↔ Q m)}.ncard : ℝ) ≤ η * N) →
    ∃ L : ℝ, Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop (𝓝 L)

def shifted_large_prime_square_count_bound : Prop :=
  ∀ z g N : ℕ, 1 ≤ z →
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) ≤
      (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def finite_prime_criterion_6 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ δ : ℝ,
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ) / N) atTop (𝓝 δ)

def exists_squarefree_gap_density_1 : Prop :=
  finite_prime_set_condition_1 → finite_prime_product_condition → prime_factor_distribution_condition → shifted_large_prime_square_count_bound → finite_prime_criterion_6

def prime_finset_condition_2 : Prop :=
  squarefree_mean_formula → finite_prime_set_condition_1 → prime_count_condition → finite_prime_criterion_6 → prime_factor_count_condition_1

end w_arith.FiniteIndexFilters
