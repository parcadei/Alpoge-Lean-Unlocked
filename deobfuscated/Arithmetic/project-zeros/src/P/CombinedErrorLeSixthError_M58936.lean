module
public import P.NegMulErrorBound_M48366

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds

open com_125 ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

theorem combined_error_le_sixth_error (sc : RationalUltrascale) (aev_102 : modular_divisibility_data_condition_1 sc) (ϖ : ℝ) (hϖ : sc.T ≤ ϖ) :
    3 * (4 * neg_mul_error_bound sc 5 + 20 * neg_mul_error_bound sc 5 + 100 / ϖ) ≤ neg_mul_error_bound sc 6 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  set u : ℝ := sc.T ^ (1 / 729 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_loc_18580 _
  have ten_101 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 729) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
    congr 1
    ring
  have h_le_2983 : neg_mul_error_bound sc 5 = (u ^ 3)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold neg_mul_error_bound
    norm_num
  have h_le_3914 : neg_mul_error_bound sc 6 = (u ^ 1)⁻¹ := by
    rw [← ten_101, ← Real.rpow_neg h_loc_18580.le]
    unfold neg_mul_error_bound
    norm_num
  have h_loc_23 : sc.T = u ^ 729 := by
    rw [← ten_101]
    norm_num
  have h_loc_20539 : (20 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 729 < 20 ^ 729 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h2 : (20 : ℝ) ^ 729 ≤ (10 ^ 2) ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) 729
    have h3 : ((10 : ℝ) ^ 2) ^ 729 < 10 ^ 5000 := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have h_loc_10516 : sc.T < sc.T :=
      calc sc.T = u ^ 729 := h_loc_23
        _ < 20 ^ 729 := h1
        _ ≤ (10 ^ 2) ^ 729 := h2
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := adj_101
    exact lt_irrefl _ h_loc_10516
  have hu3 : u ^ 3 ≤ ϖ := by
    refine le_trans ?_ hϖ
    rw [h_loc_23]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_lt_67 : 0 < u ^ 3 := by positivity
  have h_loc_18083 : 100 / ϖ ≤ 100 * (u ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h_lt_67 hu3) (by norm_num)
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by nlinarith
  have h_le_5143 : (u ^ 2)⁻¹ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu2
  have hx : 372 * (u ^ 3)⁻¹ ≤ (u ^ 1)⁻¹ := by
    have e1 : 372 * (u ^ 3)⁻¹ = (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ := by
      rw [show u ^ 3 = u ^ 2 * u ^ 1 by ring, mul_inv]
      ring
    rw [e1]
    have h_le_279 : 372 * (u ^ 2)⁻¹ ≤ 1 := by
      have : (372 : ℝ) * (400 : ℝ)⁻¹ ≤ 1 := by norm_num
      nlinarith
    calc (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ ≤ 1 * (u ^ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right h_le_279 (by positivity)
      _ = (u ^ 1)⁻¹ := one_mul _
  rw [h_le_2983, h_le_3914]
  linarith

end ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds
