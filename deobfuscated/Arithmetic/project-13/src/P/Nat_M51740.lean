import P.PrimitiveElementConstant_M71569
import P.HeightBoundOfDegreewiseEstimate_M26213

namespace w_arith.E
open translated_modular_norm AbcStatement_1

namespace finite_set_log_bound

variable {h y c c' a b : ℕ}

theorem rooted_direction_relation.exp (ha : rooted_direction_relation h y c a) : rooted_direction_relation (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : rooted_direction_relation h y 0 k)
include hy hk

omit hy hk

end finite_set_log_bound
open finite_set_log_bound

end w_arith.E
