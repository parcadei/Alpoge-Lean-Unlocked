module
public import P.Tower_M26075
public import P.SharpInequalityAt_M24050

@[expose] public section

namespace AbcStatement_1

def arithmetic_condition_3 : Prop := ∀ d n : ℕ, SharpInequalityAt_1 d (1 / (n + 1)) (tower_1 (100 * (d + 1)) (d + n) : ℕ)

end AbcStatement_1
