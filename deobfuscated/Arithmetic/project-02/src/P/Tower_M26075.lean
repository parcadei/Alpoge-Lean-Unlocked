module
public import P.EtaleSolution_M71087

@[expose] public section

namespace AbcStatement_1

def tower_1 : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower_1 h x

def sum_product_condition_1 : Prop := ∀ n : ℕ, NaturalInequalityAt_1 (1 / (n + 1)) (tower_1 10 (2 ^ 15 * (n + 2)) : ℕ)

def additive_growth_condition : Prop := ∀ d n : ℕ, EtaleSolution d (1 / (n + 1)) (tower_1 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end AbcStatement_1
