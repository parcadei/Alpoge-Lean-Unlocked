import P.TransferDerivationBounds_M47247

namespace w_arith.Roth_1.Subspace_1

def singleBound_1 (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

def effective_subspace_condition_1 : Prop := uniform_effective_subspace_bounds singleBound_1 fun n => 4 ^ n * (n + 1) ^ 2

end w_arith.Roth_1.Subspace_1
