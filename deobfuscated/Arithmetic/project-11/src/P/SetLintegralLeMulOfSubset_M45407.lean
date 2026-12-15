import P.EtaleSolutionOfGrowth_M04963
import P.SetLintegralLeMulOfSubset_M06157
import P.LogExpPolynomialBound_M74499

namespace w_arith.PrimeSumEstimates
open E witt_lift_polynomial_condition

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

private theorem self_le_prime_power_window (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem pairing_degree_le_pow {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ≤ 2 ^ (9 * x + 23) := by
  have mul_106 : k + 2 ≤ 2 ^ (x + 1) := lintegral_le_of_exceptional_set hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have shifted_commutator_sandwich_eq_zero : k + 1 ≤ 2 ^ (x + 1) := succ_le_two_pow_succ hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 32 ≤ 2 ^ 5 by norm_num) (exists_uniform_power_bound shifted_commutator_sandwich_eq_zero 2)) (lintegral_le_of_exceptional_set (lintegral_le_of_exceptional_set
    (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 128 ≤ 2 ^ 7 by norm_num) (exists_uniform_power_bound mul_106 2)) (exists_uniform_power_bound mul_106 5)) (set_lintegral_le_mul_of_subset c (exists_uniform_power_bound mul_106 5)) (by omega))
    (set_lintegral_le_mul_of_subset c (exists_uniform_power_bound shifted_commutator_sandwich_eq_zero 3)) (by omega))) (by omega)

theorem polynomial_degree_bounds_1 {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ pow_four_half_size_sub_one l ∧ 4 * (pow_four_half_size_sub_one l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := self_le_prime_power_window j
  rw [pow_four_half_size_sub_one, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem degree_parameter_le_exponential {l : ℕ} (hl : 16 ≤ l) : degree_parameter l ≤ 2 ^ (10 * (l * (pow_four_half_size_sub_one l + 1))) := by
  obtain ⟨h₁, h₂⟩ := polynomial_degree_bounds_1 hl
  have hN : growth_index_2 l ≤ 2 ^ (1 + l + l * 2) :=
    set_lintegral_le_mul_of_subset (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (exists_uniform_power_bound (show pow_four_half_size_sub_one l + 1 ≤ 2 ^ l by omega) 2)
  unfold degree_parameter MultivariatePolynomialCoefficients.polynomial_rank_bound
  generalize pow_four_half_size_sub_one l = m at *
  refine lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (exists_uniform_power_bound (show 2 * m ≤ 2 ^ l by omega) _))) (exists_uniform_power_bound (succ_le_two_pow_succ hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem auxiliary_index_card_le {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds (translated_modular_norm.pow_mul_unit_identity d (88 * P) 4 (800 * P) (pow_four_half_size_sub_one (800 * P)) (degree_parameter (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (pow_four_half_size_sub_one (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := polynomial_degree_bounds_1 (show 16 ≤ 800 * P by omega)
  have hκ := degree_parameter_le_exponential (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold translated_modular_norm.pow_mul_unit_identity translated_modular_norm.cross_ratios_in_subfield translated_modular_norm.configuration_permutation_subgroup
  generalize degree_parameter (800 * P) = κ at *
  generalize pow_four_half_size_sub_one (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 8 ≤ 2 ^ 3 by norm_num) (exists_uniform_power_bound (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (self_le_prime_power_window (800 * P + 4 + 1))
  have hG := set_lintegral_le_mul_of_subset (lifted_filtration_mono (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (show 8 ≤ 2 ^ 3 by norm_num) (self_le_prime_power_window d)) (d + 1)) h₃) (succ_le_two_pow_succ hκ)
  have hk := set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 100 ≤ 2 ^ 7 by norm_num) (self_le_prime_power_window d)) (exists_uniform_power_bound (self_le_prime_power_window (88 * P)) 4))
    ((add_comm _ _).trans_le (lintegral_le_of_exceptional_set hG hT (by omega)))
  exact lifted_filtration_mono (pairing_degree_le_pow (by omega) hk) (by omega)

theorem prime_residue_count_bound {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    prime_residue_bound_of_binary_bound log_count_bound a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [prime_residue_bound_of_binary_bound, weighted_order_bound.recursive_index_bound, prime_level_bound_of_quaternary_bound, prime_power_level_bound, weighted_order_bound.log_card_bound]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have padic_value_prime_zpow : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have h_le_5781 : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have differential_generating_system_2 := exists_uniform_power_bound hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    lifted_filtration_mono (lintegral_le_of_exceptional_set (set_lintegral_le_mul_of_subset (show 2 ≤ 2 ^ 1 by norm_num) (set_lintegral_le_mul_of_subset (show 1000 ≤ 2 ^ 10 by norm_num) differential_generating_system_2))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact lifted_filtration_mono (exists_uniform_power_bound hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : residue_level_bound s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    lifted_filtration_mono (exists_uniform_power_bound hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have eventually_zero_of_wronskian_eq_zero : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : prime_power_bound_1 c n (residue_level_bound s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := set_lintegral_le_mul_of_subset (c₁.trans (set_lintegral_le_mul_of_subset (le_refl (2 ^ 20)) (exists_uniform_power_bound (self_le_prime_power_window P) 5))) padic_value_prime_zpow
    have hd : local_log_prime_level_bound (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (prime_level_sq_le (set_lintegral_le_mul_of_subset (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) padic_value_prime_zpow).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * local_log_prime_level_bound (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := lifted_filtration_mono (b := 2 ^ 28 * (P * n * P)) (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 128 ≤ 2 ^ 7 by norm_num)
      (exists_uniform_power_bound padic_value_prime_zpow 3)) (hd.trans (self_le_prime_power_window _))) (exists_uniform_power_bound hb 4)) (exists_uniform_power_bound hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (exists_uniform_power_bound h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize prime_power_bound_1 c n (residue_level_bound s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := lifted_filtration_mono (b := 2 ^ 62 * W) (set_lintegral_le_mul_of_subset (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (show 100 ≤ 2 ^ 7 by norm_num)
    (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hR) (exists_uniform_power_bound hD 2)) 3)) 200) (exists_uniform_power_bound (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : log_count_bound n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    lifted_filtration_mono (exists_uniform_power_bound hQ _) ((Nat.mul_le_mul_left _ (residue_index_mul_le hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact lifted_filtration_mono (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) differential_generating_system_2) (succ_le_two_pow_succ (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hL) hR))) 2)
    (by omega)

theorem finite_cardinality_condition_holds : finite_cardinality_condition_3 := by
  intro d t
  obtain ⟨P, component_mul_projection_apply⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : translated_modular_norm.height_one_prime_weight 4 d t = 800 * P := by rw [translated_modular_norm.height_one_prime_weight, component_mul_projection_apply]; ring
  have eval_append_rename_right : translated_modular_norm.height_degree_bound_3 d t = 88 * P := by rw [translated_modular_norm.height_degree_bound_3, component_mul_projection_apply]; ring
  have hd : 2 * (d + 1) ≤ P := component_mul_projection_apply ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := auxiliary_index_card_le (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := polynomial_degree_bounds_1 (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := prime_residue_count_bound (s := d + 1) (n := pow_four_half_size_sub_one (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [finite_family_bound_of_bounds, uniform_dimension_bound_1, int_matrix_family_bound, finite_family_bound, directional_order, translated_modular_norm.theta_conjugation_inverse_matrix, ExplicitBounds_1.NumberFieldIdeals_2.combined_polynomial_bound_1, ExplicitBounds_1.NumberFieldIdeals_2.integral_degree_bound_5, el, eval_append_rename_right]
  rw [mul_assoc 2500, ← component_mul_projection_apply]
  generalize prime_residue_bound_of_binary_bound log_count_bound _ _ _ _ = B at hB ⊢
  generalize ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds _ = k at hk ⊢
  have n0 : 0 < pow_four_half_size_sub_one (800 * P) + 1 := Nat.succ_pos _
  generalize pow_four_half_size_sub_one (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have padic_value_prime_zpow : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    lifted_filtration_mono (set_lintegral_le_mul_of_subset (le_refl (2 ^ 86)) (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (exists_uniform_power_bound (self_le_prime_power_window P) 7) (exists_uniform_power_bound padic_value_prime_zpow 2)) padic_value_prime_zpow)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := set_lintegral_le_mul_of_subset (self_le_prime_power_window (88 * P)) (set_lintegral_le_mul_of_subset c ((add_comm _ _).trans_le (lintegral_le_of_exceptional_set
    (set_lintegral_le_mul_of_subset (self_le_prime_power_window (d + 1)) (exists_uniform_power_bound (self_le_prime_power_window (88 * P)) 4)) (set_lintegral_le_mul_of_subset c (exists_uniform_power_bound (self_le_prime_power_window (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (lintegral_le_of_exceptional_set hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (lintegral_le_of_exceptional_set (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hB) hk) h₁ (by omega))
  exact lifted_filtration_mono (succ_le_two_pow_succ h₂) (le_trans (by omega) top)

end w_arith.PrimeSumEstimates
