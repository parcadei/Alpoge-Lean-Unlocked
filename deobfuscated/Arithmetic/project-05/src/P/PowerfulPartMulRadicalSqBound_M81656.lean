module
public import P.ModifyIdeal_M58571
public import P.LogParameterIntegrality_M95130

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

def finite_set_condition_14 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (prime_level_bound_1 m : ℝ)) ≤ C * (n : ℝ) ^ (2 + ε)

def powerful_part_mul_radical_sq_bound : Prop :=
  ∀ m : ℕ, 0 < m → prime_level_bound_1 m * naturalRadical_1 m ^ 2 ≤ m ^ 2

def finite_selection_condition_1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), naturalRadical_1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, naturalRadical_1 (f i)

def finite_set_condition_16 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ naturalRadical_1 (∏ m ∈ Finset.Ioc n (n + k), m)

def finite_set_property_5 : Prop := separable_polynomial_radical_lower_bound_1 → finite_set_condition_16

def finite_set_condition_of_selection : Prop :=
  powerful_part_mul_radical_sq_bound → finite_selection_condition_1 → finite_set_condition_16 → finite_set_condition_14

end w_arith.FiniteIndexFilters
