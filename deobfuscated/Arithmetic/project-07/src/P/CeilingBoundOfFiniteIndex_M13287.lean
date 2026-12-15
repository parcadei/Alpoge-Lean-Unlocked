module
public import P.ExistsFiniteFamilyBound_M50868

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition
open w_arith.PolynomialMeasure_10.Pair

def finite_family_threshold (m₀ : ℝ → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ m ≥ m₀ δ, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, complex_family_size x = m ∧ integer_vector_weight_1 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def approximation_scale (m₀ : ℝ → ℕ) (ε : ℝ) : ℝ := 204 * iteration_bound (ε / 8) * (2 * m₀ (ε / 8) + 1) ^ 3

def integer_triple_cardinality_bound (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, complex_family_size x = m) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (1 + r ^ 2 / √(m : ℝ))

def finite_index_hypothesis_1 : Prop := is_dedekind_bound → finite_index_set_condition_1 → ∀ m₀, finite_family_threshold m₀ → finite_family_size_bound_2 (approximation_scale m₀)

def finite_family_condition_19 : Prop := ∀ m₀, finite_family_size_bound_2 (approximation_scale m₀) → integer_triple_cardinality_bound fun n => ⌈approximation_scale m₀ (1 / (n + 1))⌉₊

theorem ceiling_bound_of_finite_index (divisors : is_dedekind_bound) (compact_product_measure_estimate : finite_index_set_condition_1) (m₀ : ℝ → ℕ) (small : finite_family_threshold m₀)
    (degree_height_condition_mono : finite_index_hypothesis_1) (etale_solution_of_power_series : finite_family_condition_19) : integer_triple_cardinality_bound fun n => ⌈approximation_scale m₀ (1 / (n + 1))⌉₊ :=
  etale_solution_of_power_series m₀ (degree_height_condition_mono divisors compact_product_measure_estimate m₀ small)

end w_arith.PolynomialMeasure_10.subspace_bound_condition
