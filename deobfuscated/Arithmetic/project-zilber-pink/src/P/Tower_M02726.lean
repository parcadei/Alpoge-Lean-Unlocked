import Mathlib

namespace w_arith.E.MultiplicativeMajorantFamily

def tower_1 : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ tower_1 m n

end w_arith.E.MultiplicativeMajorantFamily
