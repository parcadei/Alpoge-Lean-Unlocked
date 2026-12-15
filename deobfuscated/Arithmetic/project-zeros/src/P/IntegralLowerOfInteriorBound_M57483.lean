module

public import P.WeightedGroupProfile_M39422

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum

open MeasureTheory

theorem integral_lower_of_interior_bound {η β a Δ l : ℝ} (hη : 0 < η) (h_le_2958 : η ≤ β) (h_arg_4317 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) {h : ℝ → ℝ} (hm : Measurable h) (h0 : ∀ u, 0 ≤ h u) (hl : ∀ u, h u ≤ l)
    (hei_109 : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η → (1 - β) * l ≤ h u) :
    l * Δ / 8 ≤ ∫ u in a..a + Δ, h u ∧
      ∫ u in a..a + Δ, |h u - (∫ v in a..a + Δ, h v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, h v := by
  have h_ne_zero_829 : 0 < Δ := by linarith
  have h_ne_zero_1056 : 0 ≤ β := hη.le.trans h_le_2958
  have hlo_200 : 0 ≤ l := (h0 0).trans (hl 0)
  have hii : ∀ x y : ℝ, IntervalIntegrable h volume x y := fun x y =>
    (intervalIntegrable_const (c := l)).mono_fun' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        show ‖h u‖ ≤ l
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hl u)
  set M := ∫ v in a..a + Δ, h v with h_arg_5284
  have hb1 : a ≤ a + β := by linarith
  have h_loc_22744 : a + β ≤ a + Δ - β - η := by linarith
  have hb2 : a + Δ - β - η ≤ a + Δ := by linarith
  have hsplit : M = (∫ v in a..a + β, h v) + (∫ v in a + β..a + Δ - β - η, h v) +
      ∫ v in a + Δ - β - η..a + Δ, h v := by
    rw [h_arg_5284, intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have hmid : (a + Δ - β - η - (a + β)) * ((1 - β) * l) ≤
      ∫ v in a + β..a + Δ - β - η, h v := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on h_loc_22744 intervalIntegrable_const (hii _ _)
      fun u hu => hei_109 u hu.1 hu.2
  have hlo : (a + Δ - β - η - (a + β)) * ((1 - β) * l) ≤ M := by
    have := intervalIntegral.integral_nonneg (μ := volume) hb1 fun u _ => h0 u
    have := intervalIntegral.integral_nonneg (μ := volume) hb2 fun u _ => h0 u
    linarith
  have height_linear_forms_le : M ≤ l * Δ := by
    have := intervalIntegral.integral_mono_on (by linarith : a ≤ a + Δ) (hii _ _)
      (intervalIntegrable_const (c := l)) fun u _ => hl u
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h_loc_20176 : l * Δ - M ≤ 4 * β * l := by
    have f1 : (Δ - 3 * β) * ((1 - β) * l) ≤ (a + Δ - β - η - (a + β)) * ((1 - β) * l) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hlo_200)
    have f2 : β * l * Δ ≤ β * l * 1 := mul_le_mul_of_nonneg_left hΔ (mul_nonneg h_ne_zero_1056 hlo_200)
    have map_ring_bifiltration_exp_mul_exp : 0 ≤ β * β * l := by positivity
    nlinarith
  have h_loc_18941 : l * Δ / 8 ≤ M := by
    have e1 : Δ / 4 ≤ a + Δ - β - η - (a + β) := by linarith
    have e2 : 3 / 4 ≤ 1 - β := by linarith
    have : Δ / 4 * (3 / 4 * l) ≤ (a + Δ - β - η - (a + β)) * ((1 - β) * l) :=
      mul_le_mul e1 (mul_le_mul_of_nonneg_right e2 hlo_200) (by positivity) (by linarith)
    nlinarith
  refine ⟨h_loc_18941, ?_⟩
  have h_le_4818 : M / Δ ≤ l := by rw [div_le_iff₀ h_ne_zero_829]; linarith
  calc ∫ u in a..a + Δ, |h u - M / Δ|
      ≤ ∫ u in a..a + Δ, ((l - h u) + (l - M / Δ)) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hii _ _).sub intervalIntegrable_const).abs
          ((intervalIntegrable_const.sub (hii _ _)).add intervalIntegrable_const)
          fun u _ => abs_le.2 ⟨by linarith [hl u], by linarith [hl u]⟩
    _ = (l * Δ - M) + (l * Δ - M) := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hii _ _))
            intervalIntegrable_const,
          intervalIntegral.integral_sub intervalIntegrable_const (hii _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
          smul_eq_mul, ← h_arg_5284]
        field_simp
        ring
    _ ≤ 64 * β / Δ * M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h_ne_zero_829]
        nlinarith

end ExtendedRiemannHypothesis_1.IntegrableSums.WeightedSum
