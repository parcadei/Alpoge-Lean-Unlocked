module
public import P.IntegerSequenceCondition_M59235

@[expose] public section

namespace Corollaries_1

def uniform_integer_condition (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i : ℕ, i < M → x i ^ 2 = ((i : ℤ) + c) ^ 2

def initial_cutoff_condition (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, integer_sequence_condition_2 M x u ∧ u 0 = y

def uniform_cutoff_condition (M : ℕ) : Prop :=
  ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, integer_sequence_condition_2 M (x + y) u ∧
    integer_sequence_condition_2 M x v ∧ integer_sequence_condition_2 M y w ∧ u 0 = v 0 + w 0 + 2 * z

def auxiliary_bound_condition_4 : Prop :=
  ∀ M₁ : ℕ, uniform_integer_condition M₁ → initial_cutoff_condition (max M₁ 2)

def uniform_bound_condition : Prop :=
  ∀ M₁ : ℕ, uniform_integer_condition M₁ → uniform_cutoff_condition (max M₁ 2)

def effective_bound_condition_3 : Prop :=
  ∀ M₀ : ℕ, initial_cutoff_condition M₀ → uniform_cutoff_condition M₀

end Corollaries_1
