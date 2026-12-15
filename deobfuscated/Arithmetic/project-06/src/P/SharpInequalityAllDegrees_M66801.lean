module
public import P.Tower_M26075
public import P.SharpInequalityAt_M24050

@[expose] public section

namespace AbcStatement_1

def SharpInequalityAllDegrees_1 : Prop := ∀ d n : ℕ,
  SharpInequalityAt_1 d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end AbcStatement_1
