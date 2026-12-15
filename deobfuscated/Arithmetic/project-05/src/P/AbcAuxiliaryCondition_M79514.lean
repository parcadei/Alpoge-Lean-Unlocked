module
public import P.Tower_M26075

@[expose] public section

namespace AbcStatement_1

def abc_auxiliary_condition : Prop := ∀ n : ℕ, NaturalInequalityAt_1 (1 / (n + 1)) (tower_1 4 (2 * 10 ^ 5 * (n + 2)) : ℕ)

def etale_bound_condition : Prop := ∀ d t : ℕ, EtaleSolution d (1 / (t + 1)) (tower_1 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement_1
