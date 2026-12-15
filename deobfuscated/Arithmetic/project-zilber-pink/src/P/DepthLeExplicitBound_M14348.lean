module
public import P.AntitoneDataOfFiniteFiltration_M39226

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open MeasureTheory Set
open scoped ENNReal

def depth (m c μ : ℝ) : ℝ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_data_of_finite_filtration m v μ}).toReal

def weight_interval (m c μ : ℝ) : Set ℝ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_data_of_finite_filtration m v μ}

theorem filtration_value_zero_of_nonpos (m v : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : antitone_data_of_finite_filtration m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [antitone_data_of_finite_filtration, Set.Ioo_eq_empty_of_le h]

theorem window_empty_of_nonpos {m μ : ℝ} (c : ℝ) (hμ : μ ≤ 0) : weight_interval m c μ = ∅ := by
  ext v
  simp [weight_interval, filtration_value_zero_of_nonpos m v hμ]

theorem depth_set_subset_interval {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    weight_interval m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨height_cons_one_le_sum, hlt⟩
  refine ⟨height_cons_one_le_sum, ?_⟩
  by_contra has_independent_restrictions
  push_neg at has_independent_restrictions
  have h_loc_9582 : m * min μ 1 ≤ 8 * v := by linarith
  rw [inverse_depth_eq_zero hm hμ h_loc_9582] at hlt
  simp at hlt

theorem volume_window_le {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (weight_interval m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (weight_interval m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (depth_set_subset_interval hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem depth_set_volume_ne_top {m : ℝ} (hm : 0 < m) (c μ : ℝ) : volume (weight_interval m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [window_empty_of_nonpos c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_window_le hm h)

theorem depth_le_explicit_bound {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (weight_interval m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_window_le hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem depth_monotone {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (weight_interval m c μ)).toReal ≤ (volume (weight_interval m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [window_empty_of_nonpos c h0]
    simp
  · refine ENNReal.toReal_mono (depth_set_volume_ne_top hm c μ') (measure_mono ?_)
    rintro v ⟨wed_100, hlt⟩
    exact ⟨wed_100, lt_of_lt_of_le hlt (filtration_value_mono m v h)⟩

theorem depth_antitone {m : ℝ} (hm : 0 < m) (μ : ℝ) : Antitone fun c : ℝ => depth m c μ := by
  intro c c' h
  show (volume (weight_interval m c' μ)).toReal ≤ (volume (weight_interval m c μ)).toReal
  refine ENNReal.toReal_mono (depth_set_volume_ne_top hm c μ) (measure_mono ?_)
  rintro v ⟨wed_100, hlt⟩
  exact ⟨wed_100, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

theorem of_real_lt_filtration_value {m c μ v : ℝ} (hm : 0 < m) (wed_100 : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < antitone_data_of_finite_filtration m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : weight_interval m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((inverse_depth_antitone hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (weight_interval m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal wed_100.le]
  linarith

theorem le_depth_of_lt_filtration_value {m c μ v : ℝ} (hm : 0 < m) (wed_100 : 0 < v)
    (h : ENNReal.ofReal c < antitone_data_of_finite_filtration m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ weight_interval m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (inverse_depth_antitone hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal wed_100.le]
    _ ≤ (volume (weight_interval m c μ)).toReal :=
        ENNReal.toReal_mono (depth_set_volume_ne_top hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

end com_125.ValuativeRankOneBounds
