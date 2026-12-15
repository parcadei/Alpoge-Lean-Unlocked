module
public import P.PairedIntegralsFinitePlaceCondition_M06487

@[expose] public section

namespace Corollaries_1

def integer_sequence_condition_2 (M : ℕ) (x : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < M, IsSquare (u i)) ∧ u 1 - u 0 = 2 * x + 1 ∧
    ∀ i : ℕ, i + 2 < M → u (i + 2) - 2 * u (i + 1) + u i = 2

def arithmetic_hypothesis_1 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, integer_sequence_condition_2 M x u ∧ u 0 = y

def arithmetic_condition_12 : Prop := buchi_integer_squares_conjecture → arithmetic_hypothesis_1

def arithmetic_condition : Prop :=
  ∃ M : ℕ, ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, integer_sequence_condition_2 M (x + y) u ∧
    integer_sequence_condition_2 M x v ∧ integer_sequence_condition_2 M y w ∧ u 0 = v 0 + w 0 + 2 * z

def arithmetic_hypothesis_11 : Prop := buchi_integer_squares_conjecture → arithmetic_condition

def arithmetic_criterion : Prop := arithmetic_hypothesis_1 → arithmetic_condition

end Corollaries_1
