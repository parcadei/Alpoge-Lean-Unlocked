module
public import P.ExistsBoundOfPolynomialFrames_M93758

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition
open w_arith.PolynomialMeasure_10.Pair

def finite_family_size_bound_2 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, complex_family_size x = n) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ C ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ))

def finite_index_condition_29 : Prop := ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, complex_family_size x = m ∧ integer_vector_weight_1 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def finite_index_set_condition_1 : Prop := ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ local_sq_error_cutoff_estimate : (Fin 3 → ℤ) → Fin 3 × Bool × ℤ × ℤ,
  (∀ x y : Fin 3 → ℤ, complex_family_size x = m → complex_family_size y = m → local_sq_error_cutoff_estimate x = local_sq_error_cutoff_estimate y → ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ 4 * ρ) ∧
    ∀ (r : ℝ) (S : Finset (Fin 3 → ℤ)), 0 ≤ r → (∀ x ∈ S, complex_family_size x = m) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) → ((S.image local_sq_error_cutoff_estimate).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2

def finite_coordinate_property : Prop := is_dedekind_bound → finite_index_set_condition_1 → finite_index_condition_29 → ∃ C : ℝ → ℝ, finite_family_size_bound_2 C

theorem exists_finite_family_bound (divisors : is_dedekind_bound) (compact_product_measure_estimate : finite_index_set_condition_1) (small : finite_index_condition_29) (linear_independence_field_intersection : finite_coordinate_property) :
    ∃ C : ℝ → ℝ, finite_family_size_bound_2 C :=
  linear_independence_field_intersection divisors compact_product_measure_estimate small

end w_arith.PolynomialMeasure_10.subspace_bound_condition
