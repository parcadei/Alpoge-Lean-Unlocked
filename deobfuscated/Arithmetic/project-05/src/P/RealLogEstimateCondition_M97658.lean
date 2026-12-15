module
public import P.Tower_M26075

@[expose] public section

namespace AbcStatement_1

def real_log_estimate_condition : Prop := ∀ n : ℕ, NaturalInequalityAt_1 (1 / (n + 1)) (tower_1 3 (36 * n + 180) : ℕ)

def log_growth_condition_1 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  144 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (naturalRadical_1 (a * b * c)) ≤ 36 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 144)

end AbcStatement_1
