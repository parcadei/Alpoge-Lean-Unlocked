module
public import P.ModifyIdeal_M58571
public import P.PrimeBound_M29757

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

def triple_spacing_condition : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ is_positive_squarefull n ∧ is_positive_squarefull (n + 1)}.ncard : ℝ) ≤ C * (x : ℝ) ^ ε

def short_interval_count_bound : Prop := {n : ℕ | compatible_with_subfield 3 n ∧ compatible_with_subfield 3 (n + 2)}.Finite

def square_mul_cube_representation : Prop := ∀ n : ℕ, is_positive_squarefull n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

def doubling_gap_for_cubic_square_solutions : Prop :=
  ∀ a b c d a' c' : ℕ, 0 < a → 0 < b → 0 < d → d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 →
    d ^ 3 * c' ^ 2 = b ^ 3 * a' ^ 2 + 1 → a < a' → 2 * a ≤ a'

def natural_growth_condition : Prop :=
  ∀ b d X : ℕ, 0 < b → 0 < d →
    {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1}.ncard ≤
      Nat.log 2 X + 1

def natural_growth_of_number_condition : Prop := doubling_gap_for_cubic_square_solutions → natural_growth_condition

def natural_bound_1 : Prop :=
  ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt_1 ε K → ∀ n a b c d : ℕ, 0 < n → n = a ^ 2 * b ^ 3 →
    n + 1 = c ^ 2 * d ^ 3 → ((b * d : ℕ) : ℝ) ^ ((1 + ε) / 2) ≤ K * ((n + 1 : ℕ) : ℝ) ^ ε

def consecutive_count_subpower : Prop :=
  square_mul_cube_representation → natural_growth_condition → natural_bound_1 → SmoothHypersurfaceEstimates → triple_spacing_condition

def natural_number_condition_2 : Prop := (∃ K, polynomial_estimate_condition (1 / 10) K) → short_interval_count_bound

end w_arith.FiniteIndexFilters
