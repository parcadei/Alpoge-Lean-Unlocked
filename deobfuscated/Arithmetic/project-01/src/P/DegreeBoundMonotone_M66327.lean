import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1

private theorem double_exponential_mono {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem degree_bound_monotone (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    recursive_bound_with_fourfold_iterate d n L ≤ recursive_bound_with_fourfold_iterate d n L' := by
  unfold recursive_bound_with_fourfold_iterate hei_104
  exact Nat.mul_le_mul_left _ (by omega)

private theorem lt_recursive_degree_bound (d n L : ℕ) : L < recursive_bound_with_fourfold_iterate d n L := by
  unfold recursive_bound_with_fourfold_iterate hei_104
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem height_power_double_exp_bound (h_loc_22189 : log_height_power_double_exp_bound) (d L : ℕ) :
    (log_height_bound_2 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + log_height_bound_1 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (h_loc_22189 d L)

private theorem recursive_height_base_bound (h_loc_21587 : number_field_log_condition) (h_loc_22189 : log_height_power_double_exp_bound) (n d L : ℕ) :
    recursive_height_bound d n 0 L ≤ 2 ^ 2 ^ (L + log_height_bound_1 d) := by
  have h : recursive_height_bound d n 0 L ≤ log_height_bound_2 d L := by
    rw [recursive_height_bound]
    exact h_loc_21587 d _ _ (double_exponential_mono (Nat.le_add_right L (8 * (d + 3))))
  calc recursive_height_bound d n 0 L ≤ log_height_bound_2 d L + 2 := by omega
    _ ≤ (log_height_bound_2 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := h_loc_22189 d L

private theorem triple_product_double_exp_bound {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_loc_2605 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem logarithmic_height_estimate : uniform_log_bound_condition := by
  intro h_loc_21587 h_loc_22189 d n s
  induction s with
  | zero =>
    intro L
    have h := lt_recursive_degree_bound d n (L + (0 + 1) * log_height_bound_1 d)
    exact (recursive_height_base_bound h_loc_21587 h_loc_22189 n d L).trans (double_exponential_mono (by omega))
  | succ s ih =>
    intro L
    have h_loc_2468 : L + log_height_bound_1 d + (s + 1) * log_height_bound_1 d = L + (s + 1 + 1) * log_height_bound_1 d := by
      ring
    have h_loc_7739 := ih (L + log_height_bound_1 d)
    rw [h_loc_2468] at h_loc_7739
    have h_le_527 : L + log_height_bound_1 d ≤ L + (s + 1 + 1) * log_height_bound_1 d := by nlinarith
    have h_loc_14932 := lt_recursive_degree_bound d n (L + (s + 1 + 1) * log_height_bound_1 d)
    rw [recursive_height_bound]
    exact triple_product_double_exp_bound (double_exponential_mono (degree_bound_monotone d n (by omega)))
      ((height_power_double_exp_bound h_loc_22189 d L).trans (double_exponential_mono (by omega))) h_loc_7739

end w_arith.FixedDegree_1
