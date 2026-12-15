module
public import P.Tower_M26075

@[expose] public section

namespace AbcStatement_1

def AbcInequality_1 : Prop := ∀ n : ℕ, NaturalInequalityAt_1 (1 / (n + 1)) (tower_1 3 (12 * n + 90) : ℕ)

def rational_abc_condition_3 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (naturalRadical_1 (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def rational_abc_bound : Prop := ∀ d t : ℕ, EtaleSolution d (1 / (t + 1)) (tower_1 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement_1
