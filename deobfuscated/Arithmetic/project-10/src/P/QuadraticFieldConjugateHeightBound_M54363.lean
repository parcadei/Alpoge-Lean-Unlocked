module
public import P.WeierstrassInvariant_M24438

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1

def uniform_finite_set_bound (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, model_range_condition X Z q.1 q.2) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def finite_set_bound_10 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, model_range_condition X Z q.1 q.2) → (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def finite_set_bound_of_measure_estimates : Prop :=
  ∀ K C : ℕ → ℕ, number_field_estimate K → uniform_measure_bound C → uniform_finite_set_bound (combined_measure_bound K C)

def finite_family_condition_36 : Prop := SmoothHypersurfaceEstimates → multivariate_degree_condition → finite_set_bound_10

def dedekind_ideal_count_condition (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))

def quadratic_field_conjugate_height_bound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C * X ^ ((5 : ℝ) / 6 + ε)

def finite_count_bound_of_uniform_measure_bound : Prop :=
  ∀ K C : ℕ → ℕ, number_field_estimate K → uniform_measure_bound C → dedekind_ideal_count_condition (combined_growth_bound_1 (combined_measure_bound K C))

def finite_sum_condition_3 : Prop := SmoothHypersurfaceEstimates → multivariate_degree_condition → quadratic_field_conjugate_height_bound

def finite_set_bound_family (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (model_arithmetic_size q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def finite_set_compatibility : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (model_arithmetic_size q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def finite_set_condition_15 : Prop :=
  ∀ K C : ℕ → ℕ, number_field_estimate K → uniform_measure_bound C →
    finite_set_bound_family (combined_measure_bound_1 (combined_measure_bound K C) (combined_growth_bound_1 (combined_measure_bound K C)))

def finite_card_condition : Prop := SmoothHypersurfaceEstimates → multivariate_degree_condition → finite_set_compatibility

def finite_set_estimate_family (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∃ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ szpiro_pair_condition q.1 q.2 ∧ 0 < σ * weierstrass_invariant q.1 q.2 ∧
      ((σ * weierstrass_invariant q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
    |(S.card : ℝ) - real_weight_of_int σ / prime_measure_scale_1 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def finite_set_estimate_condition : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    ∃ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ szpiro_pair_condition q.1 q.2 ∧ 0 < σ * weierstrass_invariant q.1 q.2 ∧
        ((σ * weierstrass_invariant q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
      |(S.card : ℝ) - real_weight_of_int σ / prime_measure_scale_1 * X ^ ((5 : ℝ) / 6)| ≤ C * X ^ ((2 : ℝ) / 3 + ε)

def finite_set_condition_12 : Prop :=
  ∀ K C : ℕ → ℕ, number_field_estimate K → uniform_measure_bound C → finite_set_estimate_family (derived_measure_bound (combined_measure_bound K C))

def finite_subset_condition : Prop := SmoothHypersurfaceEstimates → multivariate_degree_condition → finite_set_estimate_condition

end Corollaries_1.PrimeWeights_3
