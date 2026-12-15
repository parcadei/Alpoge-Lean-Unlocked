import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

private lemma lt_double_exponential (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma add_two_le_four_mul_pow (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma uni_113 (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have spe_100 : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 spe_100)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma log_height_upper_bound (hF : siegel_generator_iteration_bounds) (d L : ℕ) :
    log_height_bound_2 d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem logarithmic_growth_condition_holds_1 : logarithmic_growth_condition_2 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (lt_double_exponential (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := add_two_le_four_mul_pow _ _ _ _ (log_height_upper_bound hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have weight_difference_bound : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + log_height_bound_1 d := by
    simp only [log_height_bound_1]; omega
  calc (log_height_bound_2 d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (uni_113 _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + log_height_bound_1 d) := by rw [weight_difference_bound]

end w_arith.FixedDegree_1
