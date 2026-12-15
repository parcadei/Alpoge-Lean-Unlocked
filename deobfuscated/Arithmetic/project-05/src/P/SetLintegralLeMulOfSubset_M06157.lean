import P.LocalLogBounds_M67108

namespace w_arith.PrimeSumEstimates

section valuation_extension_condition_2
variable {x y a b : ℕ}
private theorem set_lintegral_le_mul_of_subset (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem exists_uniform_power_bound (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem lifted_filtration_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem lintegral_le_of_exceptional_set (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := lifted_filtration_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow_succ (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := lintegral_le_of_exceptional_set h (b := 0) le_rfl (Nat.zero_le a)
end valuation_extension_condition_2

theorem prime_level_sq_le {b x : ℕ} (h : 6 * b ≤ 2 ^ x) : local_log_prime_level_bound b ^ 2 ≤ 8 * x + 26 := by
  have h₁ : Nat.log 2 (6 * b) ≤ x := (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two x)
  have h₂ := Nat.sqrt_le' (Nat.log 2 (6 * b) + 1)
  unfold local_log_prime_level_bound
  generalize Nat.sqrt (Nat.log 2 (6 * b) + 1) = r at h₂
  have h₃ : (2 * r + 3) ^ 2 ≤ 8 * r ^ 2 + 18 := by
    zify
    nlinarith [sq_nonneg (2 * (r : ℤ) - 3)]
  omega

theorem two_pow_square_le_prime_power_bound {c n E : ℕ} (hc : 0 < c) (hn : 0 < n) (hE : 0 < E) :
    2 ^ n ^ 2 ≤ prime_power_bound_1 c n E := by
  have pos : 0 < local_log_prime_level_bound (c * n) := Nat.succ_pos _
  have h : n ^ 2 ≤ c * (Nat.log 2 n + 2) * n ^ 2 * local_log_prime_level_bound (c * n) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ((Nat.pow_le_pow_right two_pos h).trans (Nat.le_mul_of_pos_left _ four_pos)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem prime_power_bound_le_explicit_power {c n E j : ℕ} (hj : 2 ≤ j) (hc : c ≤ 2 ^ 17 * j) (hn : 65 ≤ n) (hn' : n < 2 ^ (4 * j - 1))
    (hE : E ≤ 2 ^ (7700 * (j * n))) :
    prime_power_bound_1 c n E ≤ 2 ^ (2 ^ 17 * ((160 * j + 31517) * (j * n * (j * n)))) := by
  have h_le_1273 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have hb : c * n ≤ 2 ^ (17 + j + (4 * j - 1)) :=
    set_lintegral_le_mul_of_subset (hc.trans (set_lintegral_le_mul_of_subset (le_refl (2 ^ 17)) Nat.lt_two_pow_self.le)) hn'.le
  have hd : local_log_prime_level_bound (c * n) ^ 2 ≤ 40 * j + 178 :=
    (prime_level_sq_le (set_lintegral_le_mul_of_subset (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
  have hl : Nat.log 2 n + 2 ≤ 4 * j := by
    have := Nat.log_lt_of_lt_pow (by omega) hn'
    omega
  have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * local_log_prime_level_bound (c * n) ^ 2 ≤ 2 ^ 17 * ((160 * j + 712) * (j * n * (j * n))) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hl)) hd).trans_eq (by ring)
  have h₂ : 128 * n ^ 3 * local_log_prime_level_bound (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤ 2 ^ (30804 * (j * n)) :=
    lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 128 ≤ 2 ^ 7 by norm_num) (exists_uniform_power_bound hn'.le 3))
      (hd.trans Nat.lt_two_pow_self.le)) (exists_uniform_power_bound hb 4)) (exists_uniform_power_bound hE 4)) (by omega)
  have h₃ : 30804 * (j * n) * (c * n) ≤ 2 ^ 17 * (30804 * (j * n * (j * n))) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hc)).trans_eq (by ring)
  have h₄ : 0 < j * n * (j * n) := by positivity
  refine lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (exists_uniform_power_bound h₂ _)) ?_
  have e : (160 * j + 31517) * (j * n * (j * n)) = (160 * j + 712) * (j * n * (j * n)) + 30805 * (j * n * (j * n)) := by
    ring
  omega

theorem prime_residue_criterion : weighted_order_height_error_bound := by
  intro hS L K j hj hK hL
  have hk := hS j hj
  have hn : 65 ≤ weighted_order_bound.depth j + 1 := Nat.succ_le_succ ((show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ weighted_order_bound.log_index j by unfold weighted_order_bound.log_index; omega)))
  have hn' : weighted_order_bound.depth j + 1 < 2 ^ (4 * j - 1) := by
    have h : 2 ^ (weighted_order_bound.log_index j + 1) ≤ 2 ^ (4 * j - 1) :=
      Nat.pow_le_pow_right two_pos (by unfold weighted_order_bound.log_index; omega)
    rw [pow_succ] at h
    unfold weighted_order_bound.depth at hn ⊢
    omega
  simp only [weighted_order_bound.height_error_term, prime_residue_bound_of_binary_bound, weighted_order_bound.recursive_index_bound, prime_level_bound_of_quaternary_bound, prime_power_level_bound]
  generalize weighted_order_bound.depth j + 1 = n at *
  generalize weighted_order_bound.size j = k at *
  obtain ⟨a, ha, a₁, a₂⟩ : ∃ a, (4 * 2 + 2) * (3 * weighted_order_bound.fiber_count_rigidity j + 5) = a ∧ 0 < a ∧ a ≤ 18030 * j :=
    ⟨_, rfl, by omega, by unfold weighted_order_bound.fiber_count_rigidity; omega⟩
  rw [ha]
  rw [mul_assoc] at hk
  have h_le_1273 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have differential_generating_system_2 := exists_uniform_power_bound hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * (j * n)) :=
    lifted_filtration_mono (lintegral_le_of_exceptional_set (set_lintegral_le_mul_of_subset (show 2 ≤ 2 ^ 1 by norm_num) (set_lintegral_le_mul_of_subset (show 1000 ≤ 2 ^ 10 by norm_num) differential_generating_system_2))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : weighted_order_bound.log_card_bound a 2 n (1000 * k ^ 8) ≤ 2 ^ (1068999085 * (j * n * (j * n))) := by
    have h₁ : (2 * 2 + 3) * a * n ≤ 126210 * (j * n) :=
      (Nat.mul_le_mul_right n (show (2 * 2 + 3) * a ≤ 126210 * j by omega)).trans_eq (mul_assoc _ _ _)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * a * n) + 10 * (2 + 2) ≤ 2776621 * (j * n) := by omega
    exact lifted_filtration_mono (exists_uniform_power_bound hX _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  have hD := prime_power_bound_le_explicit_power (c := (2 * 2 + 3) * a) (E := residue_level_bound 2 (1000 * k ^ 8)) hj (by omega) hn hn'
    (lifted_filtration_mono (exists_uniform_power_bound hX (4 * 2 + 12)) (by omega))
  have hD' := two_pow_square_le_prime_power_bound (c := (2 * 2 + 3) * a) (n := n) (E := residue_level_bound 2 (1000 * k ^ 8))
    (by omega) (by omega) (Nat.pow_pos (by omega))
  generalize weighted_order_bound.log_card_bound a 2 n (1000 * k ^ 8) = R at *
  generalize prime_power_bound_1 ((2 * 2 + 3) * a) n (residue_level_bound 2 (1000 * k ^ 8)) = D at *
  have eva_110 : j * n ≤ j * n * (j * n) := Nat.le_mul_self _
  have e₁ : 2 ^ 28 * j ^ 2 * (j + 300) * n ^ 2 * K = 2 ^ 28 * ((j * (j * n * (j * n)) + 300 * (j * n * (j * n))) * K) := by
    ring
  rw [show (160 * j + 31517) * (j * n * (j * n)) = 160 * (j * (j * n * (j * n))) + 31517 * (j * n * (j * n)) by ring] at hD
  generalize j * n * (j * n) = U at *
  have hm : (R + 1) * D ^ 2 ≤ 2 ^ (41943040 * (j * U + 300 * U)) := lifted_filtration_mono (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hR) (exists_uniform_power_bound hD 2)) (by omega)
  have h_loc_4295 := (hL _ (hD'.trans ((Nat.le_self_pow two_ne_zero D).trans (Nat.le_mul_of_pos_left _ R.succ_pos)))).trans
    (exists_uniform_power_bound hm K)
  have hW : j * U + 300 * U ≤ (j * U + 300 * U) * K := Nat.le_mul_of_pos_right _ hK
  rw [mul_assoc] at h_loc_4295
  refine lifted_filtration_mono (lintegral_le_of_exceptional_set (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) differential_generating_system_2)
    (succ_le_two_pow_succ (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ h_loc_4295) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) ?_
  rw [e₁]
  omega

end w_arith.PrimeSumEstimates
