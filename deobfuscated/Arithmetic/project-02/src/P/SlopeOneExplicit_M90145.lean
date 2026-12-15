import P.SlopeTwoWith_M51186

namespace w_arith.Flat

def SlopeTwoExplicit_1 : Prop := SlopeTwoWith_1 (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def SlopeOneExplicit_1 : Prop :=
  SlopeOneWith_1 (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end w_arith.Flat
