module
public import P.ModularResidueValue_M31420

public section

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module Height

namespace modular_form_estimates

variable {F : Type} [Field F] [NumberField F]

private def field_cardinality_bound (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_le_field_bound (m : ℕ) (h : 200 ≤ m) : (2 : ℕ) ^ 200 ≤ field_cardinality_bound m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem large_prime_power_lower_bound {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : (2 : ℝ) ^ 200 ≤ p := by
  have h : (2 : ℕ) ^ 200 ≤ weierstrass_degree_bound_1 := two_pow_le_field_bound (2 ^ 160) (by norm_num)
  exact_mod_cast h.trans hp

theorem hundred_le_log_of_degree_bound {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : 100 ≤ Real.log p := by
  have hl := Real.log_le_log (by positivity) (large_prime_power_lower_bound hp)
  rw [Real.log_pow] at hl
  have := Real.log_two_gt_d9
  push_cast at hl
  linarith

theorem linear_le_pow_twenty_one {L : ℝ} (hL : 100 ≤ L) : 2400 * L + 80000 ≤ L ^ 21 := by
  have h_le_6587 : (100 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
  have hm : L * 100 ^ 20 ≤ L ^ 21 := by
    calc L * 100 ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_left h_le_6587 (by linarith)
      _ = L ^ 21 := by ring
  norm_num at hm
  linarith

theorem ht_nonneg_of_number_field (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem log_height_nat_cast_le_finrank_mul_log (n : ℕ) : logHeight₁ (n : F) ≤ finrank ℚ F * Real.log n := by
  have h := logHeight₁_sum_le (K := F) (Finset.range n) (fun _ => (1 : F))
  simpa [logHeight₁_one, totalWeight_eq_finrank] using h

theorem height_div_discriminant_bound (x : F) : ht x ≤ ht (x / 1728) + 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1728 : (1728 : F) ≠ 0 := by exact_mod_cast (show (1728 : ℕ) ≠ 0 by norm_num)
  have hn : logHeight₁ (1728 : F) ≤ finrank ℚ F * 1728 := by
    have h := log_height_nat_cast_le_finrank_mul_log (F := F) 1728
    have exh_100 := Real.log_le_sub_one_of_pos (x := (1728 : ℝ)) (by norm_num)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
    nlinarith
  have hmul : logHeight₁ x ≤ logHeight₁ (x / 1728) + logHeight₁ (1728 : F) := by
    have := logHeight₁_mul_le (x / 1728) (1728 : F)
    rwa [div_mul_cancel₀ x h1728] at this
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem one_add_log_abs_discr_nonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem le_of_log_power_bound {x K : ℝ} {m : ℕ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (h : x ≤ K * Real.log x ^ m) : x ≤ (K * (2 * m) ^ m) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, mul_one] at h ⊢
    nlinarith
  have hx0 : 0 ≤ x := by linarith
  have h_loc_23855 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hε : (0 : ℝ) < 1 / (2 * m) := by positivity
  have exh_100 : Real.log x ≤ 2 * m * x ^ (1 / (2 * m : ℝ)) := by
    have := Real.log_le_rpow_div hx0 hε
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have hle_124 : 0 ≤ Real.log x := Real.log_nonneg hx
  have ten_101 : Real.log x ^ m ≤ (2 * m) ^ m * √x := by
    calc Real.log x ^ m ≤ (2 * m * x ^ (1 / (2 * m : ℝ))) ^ m := pow_le_pow_left₀ hle_124 exh_100 m
      _ = (2 * m) ^ m * √x := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]
        congr 2
        field_simp
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hxs : x = √x * √x := (Real.mul_self_sqrt hx0).symm
  have hle : √x ≤ K * (2 * m) ^ m := by
    have : √x * √x ≤ (K * (2 * m) ^ m) * √x := by
      rw [← hxs]
      calc x ≤ K * Real.log x ^ m := h
        _ ≤ K * ((2 * m) ^ m * √x) := mul_le_mul_of_nonneg_left ten_101 hK
        _ = (K * (2 * m) ^ m) * √x := by ring
    exact le_of_mul_le_mul_right this hs
  calc x = √x ^ 2 := by rw [sq, ← hxs]
    _ ≤ (K * (2 * m) ^ m) ^ 2 := pow_le_pow_left₀ hs.le hle 2

theorem weierstrass_estimate_of_auxiliary (hR : global_weierstrass_condition) : dedekind_elliptic_condition := by
  intro d A hA F _ _ hd W p hΔ hp hT h_loc_17252 hN
  have h_loc_15892 : 2 * finrank ℚ F + 1 < p := by rw [hd]; exact h_loc_17252
  have hL := hundred_le_log_of_degree_bound hT
  have h_loc_8923 := linear_le_pow_twenty_one hL
  have hD := one_add_log_abs_discr_nonneg (F := F)
  have hAD : 0 ≤ |A| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg A) hD
  have h0 := ht_nonneg_of_number_field (jInv_1 W)
  have height_ratio_le := height_div_discriminant_bound (jInv_1 W)
  rcases hR F W p hΔ hp hT h_loc_15892 hN with h_loc_18716 | h_loc_1568
  · linarith
  by_cases hx : jInv_1 W / 1728 = 0 ∨ jInv_1 W / 1728 = 1
  · have hz : ht (jInv_1 W / 1728) = 0 := by
      rcases hx with hx | hx <;> rw [hx] <;> simp [ht, logHeight₁_zero, logHeight₁_one]
    linarith
  rw [not_or] at hx
  have habc := hA F hd (jInv_1 W / 1728) hx.1 hx.2
  have h_lt_84 : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) hD
  have h_loc_21849 : (1 : ℝ) / p ≤ 1 / 1200 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (large_prime_power_lower_bound hT))
  have hc : (23 / 24 + 1 / (p : ℝ)) * ht (jInv_1 W) ≤ (23 / 24 + 1 / 1200) * ht (jInv_1 W) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  linarith

theorem weierstrass_property_of_arithmetic_condition (hH : dedekind_elliptic_condition) : weierstrass_prime_bound_of_discriminant := by
  intro c γ d A hI hA F _ _ hd W p hΔ h_loc_15807 hp hN
  have hD := one_add_log_abs_discr_nonneg (F := F)
  have hB : 0 ≤ 50 * |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg A)) hD
  have h_loc_15222 : 0 ≤ (d : ℝ) + 50 * |A| * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hK2 : (0 : ℝ) ≤ (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have hlast : (0 : ℝ) ≤ c * (2 * (d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|))) ^ γ :=
    mul_nonneg hc0 (pow_nonneg (by linarith) γ)
  have adj_101 : (0 : ℝ) ≤ weierstrass_degree_bound_1 := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  by_cases hT : weierstrass_degree_bound_1 ≤ p
  swap
  · have : (p : ℝ) ≤ weierstrass_degree_bound_1 := by exact_mod_cast (not_le.mp hT).le
    linarith
  by_cases h2 : 2 * d + 1 < p
  swap
  · have : (p : ℝ) ≤ 2 * d + 1 := by exact_mod_cast not_lt.mp h2
    linarith
  have h_loc_19600 := hH d A hA F hd W p hΔ hp hT h2 hN
  have h_loc_2541 := hI F W p hΔ h_loc_15807 hp hN
  rw [hd] at h_loc_2541
  have h0 := ht_nonneg_of_number_field (jInv_1 W)
  have h_lt_325 : 0 ≤ Real.log p ^ 21 := pow_nonneg (by linarith [hundred_le_log_of_degree_bound hT]) 21
  have hmono : ((d : ℝ) + ht (jInv_1 W)) ^ γ ≤
      ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ :=
    pow_le_pow_left₀ (by linarith) (by linarith) γ
  have hp1 : (p : ℝ) ≤
      c * ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ :=
    h_loc_2541.trans (mul_le_mul_of_nonneg_left hmono hc0)
  by_cases h_mem_2233 : Real.log p ^ 21 ≤ d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)
  · have hm : ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ ≤
        (2 * (d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|))) ^ γ :=
      pow_le_pow_left₀ (by linarith) (by linarith) γ
    have := mul_le_mul_of_nonneg_left hm hc0
    linarith
  rw [not_le] at h_mem_2233
  have hm : ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ ≤
      (2 * Real.log p ^ 21) ^ γ :=
    pow_le_pow_left₀ (by linarith) (by linarith) γ
  have hp2 : (p : ℝ) ≤ (c * 2 ^ γ) * Real.log p ^ (21 * γ) := by
    calc (p : ℝ) ≤ c * (2 * Real.log p ^ 21) ^ γ := hp1.trans (mul_le_mul_of_nonneg_left hm hc0)
      _ = (c * 2 ^ γ) * Real.log p ^ (21 * γ) := by rw [mul_pow, ← pow_mul]; ring
  have h_loc_15960 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hK : (0 : ℝ) ≤ c * 2 ^ γ := mul_nonneg hc0 (pow_nonneg zero_le_two γ)
  have key := le_of_log_power_bound h_loc_15960 hK hp2
  have e : (2 * ((21 * γ : ℕ) : ℝ)) = 42 * γ := by push_cast; ring
  rw [e] at key
  linarith

end modular_form_estimates

theorem modular_form_estimates_hold : modular_form_estimates := fun hR =>
  ⟨modular_form_estimates.weierstrass_estimate_of_auxiliary hR, modular_form_estimates.weierstrass_property_of_arithmetic_condition (modular_form_estimates.weierstrass_estimate_of_auxiliary hR)⟩

end Corollaries_1
