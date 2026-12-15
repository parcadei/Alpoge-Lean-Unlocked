module
public import P.GrowthBoundCondition_M23405
public import P.NaturalBound_M34985

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

def iterated_computable_bound (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def computation_bound_1 (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def computable_growth_condition (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ is_positive_squarefull n ∧ is_positive_squarefull (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def computation_bound_condition (B : ℕ) : Prop := ∀ n : ℕ, compatible_with_subfield 3 n → compatible_with_subfield 3 (n + 2) → n ≤ B

def consecutive_count_explicit_bound : Prop :=
  square_mul_cube_representation → natural_growth_condition → natural_bound_1 →
    ∀ j K x : ℕ, NaturalInequalityAt_1 (1 / (5 * ((j : ℝ) + 1))) K → 1 ≤ x →
      ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ is_positive_squarefull n ∧ is_positive_squarefull (n + 1)}.ncard : ℝ) ≤
        ((16 * K ^ 4 * (10 * j + 11) : ℕ) : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def effective_power_bound : Prop :=
  ∀ K : ℕ, polynomial_estimate_condition (1 / 10) K → computation_bound_condition ((5 * K) ^ 4)

def computable_iterated_bound_of_computable : Prop :=
  ∀ K : ℕ → ℕ, Computable K → Computable (iterated_computable_bound K)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
