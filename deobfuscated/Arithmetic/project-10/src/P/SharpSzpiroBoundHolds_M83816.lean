module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module

private lemma curve_height_le_discr_mul_j (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    complex_curve_height W ≤ 1729 * ‖W.Δ‖ * max 1 ‖W.c₄ ^ 3 / W.Δ‖ := by
  have h_ne_zero_1140 : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have hj : ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ = ‖W.c₄‖ ^ 3 := by
    rw [norm_div, norm_pow, div_mul_cancel₀ _ h_ne_zero_1140.ne']
  have h1 : (1 : ℝ) ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have h2 : ‖W.c₄ ^ 3 / W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_right _ _
  have abv_100 : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have hc : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, hc]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖(1728 : ℂ) * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
        rw [norm_pow, norm_mul]
        norm_num
  unfold complex_curve_height
  apply max_le
  · nlinarith
  · nlinarith

private lemma complex_curve_height_pos_of_discr_ne_zero_1 (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) : 0 < complex_curve_height W := by
  by_contra! h
  have h4 : W.c₄ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff three_ne_zero).mp <|
    le_antisymm ((le_max_left _ _).trans h) (by positivity)
  have abv_100 : W.c₆ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
    le_antisymm ((le_max_right _ _).trans h) (by positivity)
  have hc := W.c_relation
  rw [h4, abv_100] at hc
  exact hΔ (by simpa using hc)

private lemma neg_log_discr_area_le (hA : sharp_szpiro_inequality) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    -log (‖W.Δ‖ * curveArea_1 W ^ 6) ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := by
  have hS := complex_curve_height_pos_of_discr_ne_zero_1 W hΔ
  have h_ne_zero_1140 : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have hei_109 := hA W hΔ
  have hr : 0 < complex_curve_height W ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS _
  have abv_100 : (complex_curve_height W ^ (-(1 / 6 : ℝ))) ^ 6 = (complex_curve_height W)⁻¹ := by
    rw [← rpow_mul_natCast hS.le, ← rpow_neg_one]
    norm_num
  have ten_101 : (complex_curve_height W)⁻¹ ≤ curveArea_1 W ^ 6 := by
    rw [← abv_100]
    exact pow_le_pow_left₀ hr.le hei_109 6
  have hq : 0 < ‖W.Δ‖ * (complex_curve_height W)⁻¹ := mul_pos h_ne_zero_1140 (inv_pos.mpr hS)
  have hm : (0 : ℝ) < max 1 ‖W.c₄ ^ 3 / W.Δ‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hle : -log (‖W.Δ‖ * curveArea_1 W ^ 6) ≤ -log (‖W.Δ‖ * (complex_curve_height W)⁻¹) := by
    apply neg_le_neg
    exact log_le_log hq (mul_le_mul_of_nonneg_left ten_101 h_ne_zero_1140.le)
  have hsize : complex_curve_height W * (‖W.Δ‖)⁻¹ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729 := by
    rw [mul_inv_le_iff₀ h_ne_zero_1140]
    linarith [curve_height_le_discr_mul_j W hΔ]
  calc -log (‖W.Δ‖ * curveArea_1 W ^ 6) ≤ -log (‖W.Δ‖ * (complex_curve_height W)⁻¹) := hle
    _ = log (complex_curve_height W * (‖W.Δ‖)⁻¹) := by
      rw [← log_inv, mul_inv, inv_inv, mul_comm]
    _ ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729) :=
      log_le_log (mul_pos hS (inv_pos.mpr h_ne_zero_1140)) hsize
    _ = log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := log_mul hm.ne' (by norm_num)

theorem sharp_szpiro_bound_holds : sharp_szpiro_conjecture_of_inequality := by
  intro hA F _ _ W hΔ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hcard : (Fintype.card (F →+* ℂ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.Embeddings.card F ℂ
  have hloc : ∀ σ : F →+* ℂ, -log (‖σ W.Δ‖ * curveArea_1 (W.map σ) ^ 6) ≤
      log (max 1 ‖σ (jInv_1 W)‖) + log 1729 := by
    intro σ
    have h_le_6540 : (W.map σ).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero σ).mpr hΔ
    have key := neg_log_discr_area_le hA (W.map σ) h_le_6540
    have hj : σ (jInv_1 W) = (W.map σ).c₄ ^ 3 / (W.map σ).Δ := by
      simp [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
    rw [hj, ← WeierstrassCurve.map_Δ]
    exact key
  have hsum : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea_1 (W.map σ) ^ 6)) ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖)) + finrank ℚ F * log 1729 := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hloc σ
  unfold szpiro_ratio naiveCurveHeight_1
  have height_ratio_le : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea_1 (W.map σ) ^ 6)) / finrank ℚ F ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖)) / finrank ℚ F + log 1729 := by
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  rw [neg_div] at height_ratio_le
  linarith

end Corollaries_1

