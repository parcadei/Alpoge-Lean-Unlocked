import P.PowerTowerLeAckFour_M98170

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

private theorem ack_four_succ_add_three (n : ℕ) : ack 4 (n + 1) + 3 = 2 ^ (ack 4 n + 3) := by
  have h : ack 4 (n + 1) = ack 3 (ack 4 n) := ack_succ_succ 3 n
  have h_loc_9582 : 3 ≤ 2 ^ (ack 4 n + 3) :=
    calc 3 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (ack 4 n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h, ack_three]
  omega

private theorem twice_pow_two_le_of_succ_le {k m : ℕ} (h : k + 1 ≤ m) : 2 * 2 ^ k ≤ 2 ^ m :=
  calc 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h

theorem natural_number_estimate : power_tower_le_ack_four := by
  intro x
  have h2 : x + 3 ≤ ack 4 (x + 2) + 3 := by
    have := lt_ack_right 4 (x + 2)
    omega
  have h3 : 2 * 2 ^ (x + 2) ≤ ack 4 (x + 3) + 3 :=
    (twice_pow_two_le_of_succ_le h2).trans_eq (ack_four_succ_add_three (x + 2)).symm
  have hA : 2 ^ (x + 2) + 1 ≤ ack 4 (x + 3) + 3 := by
    have : 1 ≤ 2 ^ (x + 2) := Nat.one_le_two_pow
    omega
  have h4 : 2 * 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 4) + 3 :=
    (twice_pow_two_le_of_succ_le hA).trans_eq (ack_four_succ_add_three (x + 3)).symm
  have hB : 2 ^ 2 ^ (x + 2) + 1 ≤ ack 4 (x + 4) + 3 := by
    have : 1 ≤ 2 ^ 2 ^ (x + 2) := Nat.one_le_two_pow
    omega
  have h5 : 2 * 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5) + 3 :=
    (twice_pow_two_le_of_succ_le hB).trans_eq (ack_four_succ_add_three (x + 4)).symm
  have abv_100 : 2 ^ 2 ≤ 2 ^ 2 ^ 2 ^ (x + 2) := by
    have h1 : 1 ≤ 2 ^ (x + 2) := Nat.one_le_two_pow
    have h2' : 2 ^ 1 ≤ 2 ^ 2 ^ (x + 2) := Nat.pow_le_pow_right (by norm_num) h1
    exact Nat.pow_le_pow_right (by norm_num) (by simpa using h2')
  have h7 : (2 : ℕ) ^ 2 = 4 := by norm_num
  omega

end w_arith.AbelianHeights_1

