module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace com_125.Field
namespace IdealEstimates

theorem weierstrass_bound_of_root_heights {c R GradedDomain N : ℝ} {d Ω t q polynomial_ideal_point_set_condition : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (h_loc_5131 : 1 ≤ GradedDomain)
    (hN : 0 < N) (ht : c * GradedDomain ≤ t) (ht' : (t : ℝ) < c * GradedDomain + 1) (h_loc_18065 : 2 * t < Ω) (hq : 0 < q)
    (h_exists_127 : 0 < polynomial_ideal_point_set_condition) :
    (d : ℝ) * ⌊c ^ 3 * R * polynomial_ideal_point_set_condition⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / polynomial_ideal_point_set_condition +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * polynomial_ideal_point_set_condition / q + R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition + GradedDomain / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hlo_118 : (0 : ℝ) < R := by linarith
  have h_loc_9034 : (0 : ℝ) < GradedDomain := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h_loc_4957 : (0 : ℝ) < polynomial_ideal_point_set_condition := by exact_mod_cast h_exists_127
  have h_loc_7529 : (2 : ℝ) * t < Ω := by exact_mod_cast h_loc_18065
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_ne_zero_348 : (0 : ℝ) < Ω := by linarith
  have hlo_110 : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have nor_101 : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have h_loc_9592 : (0 : ℝ) < c ^ 5 := pow_pos hc0 5
  have h_le_124 : 1 ≤ c * GradedDomain := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * polynomial_ideal_point_set_condition⌋₊ / q ≤ 10 * c ^ 5 * (R * polynomial_ideal_point_set_condition / q) := by
    rw [show 10 * c ^ 5 * (R * polynomial_ideal_point_set_condition / q) = 10 * c ^ 5 * (R * polynomial_ideal_point_set_condition) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * polynomial_ideal_point_set_condition⌋₊ : ℝ) ≤ c ^ 3 * R * polynomial_ideal_point_set_condition := Nat.floor_le (by positivity)
    have h_loc_13804 : (0 : ℝ) < R * polynomial_ideal_point_set_condition := mul_pos hlo_118 h_loc_4957
    calc (d : ℝ) * ⌊c ^ 3 * R * polynomial_ideal_point_set_condition⌋₊ ≤ c * (c ^ 3 * R * polynomial_ideal_point_set_condition) :=
          mul_le_mul hd hfl (Nat.cast_nonneg _) hc0.le
      _ = c ^ 4 * (R * polynomial_ideal_point_set_condition) := by ring
      _ ≤ 10 * c ^ 5 * (R * polynomial_ideal_point_set_condition) := mul_le_mul_of_nonneg_right (by linarith) h_loc_13804.le
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / polynomial_ideal_point_set_condition ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition) = 10 * c ^ 5 * R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * GradedDomain) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) h_ne_zero_348.le]
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * GradedDomain) := by positivity
    calc 2 * c ^ 4 * R * ((Ω : ℝ) + t + 1) ≤ 2 * c ^ 4 * R * (c * (Ω + 3 * GradedDomain)) := by gcongr
      _ = 2 * c ^ 5 * R * (Ω + 3 * GradedDomain) := by ring
      _ ≤ 10 * c ^ 5 * R * ((Ω : ℝ) + GradedDomain) := by nlinarith [hB]
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (GradedDomain / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      rw [eq_div_iff hpos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have h_loc_12721 : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have par_101 : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow par_101 d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := h_loc_12721.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * GradedDomain / Ω := by
      rw [le_div_iff₀ h_ne_zero_348]
      have hc1 : c * 1 ≤ c * (c * GradedDomain) := mul_le_mul_of_nonneg_left h_le_124 hc0.le
      have hct : c * t ≤ c * (c * GradedDomain + 1) := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := mul_le_mul hd h4 (by positivity) hc0.le
        _ ≤ 8 * c ^ 2 * GradedDomain := by nlinarith
    have hfin : 8 * c ^ 2 * GradedDomain / Ω ≤ 10 * c ^ 5 * (GradedDomain / Ω) := by
      rw [show 10 * c ^ 5 * (GradedDomain / Ω) = 10 * c ^ 5 * GradedDomain / Ω by ring]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_right nor_101 h_loc_9034.le]
    linarith
  calc _ ≤ 10 * c ^ 5 * (R * polynomial_ideal_point_set_condition / q) + 10 * c ^ 5 * (R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition) +
        10 * c ^ 5 * (GradedDomain / Ω) := by linarith
    _ = _ := by ring

theorem one_le_parameter_product {c R GradedDomain : ℝ} {Ω t q polynomial_ideal_point_set_condition : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (h_loc_5131 : 1 ≤ GradedDomain)
    (ht' : (t : ℝ) < c * GradedDomain + 1) (h_mem_2487 : 1 ≤ Ω) (h_loc_18065 : Ω ≤ 2 * t) (hq : 0 < q) (h_exists_127 : 0 < polynomial_ideal_point_set_condition) :
    1 ≤ 10 * c ^ 5 * (R * polynomial_ideal_point_set_condition / q + R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition + GradedDomain / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h_loc_9034 : (0 : ℝ) < GradedDomain := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h_loc_4957 : (0 : ℝ) < polynomial_ideal_point_set_condition := by exact_mod_cast h_exists_127
  have h_ne_zero_348 : (0 : ℝ) < Ω := by exact_mod_cast h_mem_2487
  have h_loc_12475 : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast h_loc_18065
  have h_le_124 : 1 ≤ c * GradedDomain := by nlinarith
  have h_loc_9592 : c ≤ c ^ 5 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by norm_num)
  have h_le_1314 : c * GradedDomain ≤ c ^ 5 * GradedDomain := mul_le_mul_of_nonneg_right h_loc_9592 h_loc_9034.le
  have h_loc_14638 : (Ω : ℝ) ≤ 10 * c ^ 5 * GradedDomain := by linarith
  have h_loc_3471 : 1 ≤ 10 * c ^ 5 * (GradedDomain / Ω) := by
    rw [show 10 * c ^ 5 * (GradedDomain / Ω) = 10 * c ^ 5 * GradedDomain / Ω by ring, le_div_iff₀ h_ne_zero_348]
    linarith
  have hA : (0 : ℝ) ≤ R * polynomial_ideal_point_set_condition / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + GradedDomain) / polynomial_ideal_point_set_condition := by positivity
  calc (1 : ℝ) ≤ 10 * c ^ 5 * (GradedDomain / Ω) := h_loc_3471
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end IdealEstimates
end com_125.Field
