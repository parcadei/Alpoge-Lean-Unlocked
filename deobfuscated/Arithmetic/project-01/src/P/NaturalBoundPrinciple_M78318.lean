import P.PowerTowerLeAckFour_M98170

namespace w_arith.AbelianHeights_1

theorem natural_bound_principle : ack_bound_pow_two_pow := by
  intro r x a j ha
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    have hsq : a ^ 2 ^ (j + 1) = (a ^ 2 ^ j) ^ 2 := by
      rw [pow_succ, pow_mul]
    have height_bihomogeneous_le : r + 3 * (j + 1) = r + 3 * j + 3 := by omega
    rw [hsq, height_bihomogeneous_le]
    calc (a ^ 2 ^ j) ^ 2 ≤ (ack (r + 3 * j) x + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_succ_of_le ih) 2
      _ ≤ ack (r + 3 * j + 3) x := ack_add_one_sq_lt_ack_add_three _ _

end w_arith.AbelianHeights_1

