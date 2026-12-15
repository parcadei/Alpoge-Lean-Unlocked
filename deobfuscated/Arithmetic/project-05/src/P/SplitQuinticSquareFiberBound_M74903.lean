module
public import Mathlib

@[expose] public section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

def split_quintic_square_fiber_bound : Prop :=
  ∃ B : ℕ, ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
    {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def finite_family_condition_8 : Prop :=
  ∃ B : ℕ, ∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ B

def uniform_card_bound_of_square_sums : Prop :=
  ∃ B : ℕ, ∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) →
    A'.encard ≤ B

def finite_index_condition_22 : Prop :=
  ∃ B : ℕ, ∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ B

def finite_configuration_condition_2 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D →
    Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
      ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def finite_index_condition_49 : Prop :=
  ∃ B : ℕ, ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) →
    {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def finite_index_condition_2 : Prop := split_quintic_square_fiber_bound → finite_family_condition_8

def finite_index_property_6 : Prop := split_quintic_square_fiber_bound → uniform_card_bound_of_square_sums

def finite_index_criterion_10 : Prop := split_quintic_square_fiber_bound → finite_index_condition_22

def finite_index_hypothesis_2 : Prop := split_quintic_square_fiber_bound → finite_configuration_condition_2

def finite_index_relation : Prop := split_quintic_square_fiber_bound → finite_index_condition_49

def finite_index_bound_22 : Prop := uniform_card_bound_of_square_sums → finite_index_condition_22

def finite_index_estimate_1 : Prop := uniform_card_bound_of_square_sums → finite_configuration_condition_2

end Corollaries_1.intermediate_field_valuation_extension_condition
