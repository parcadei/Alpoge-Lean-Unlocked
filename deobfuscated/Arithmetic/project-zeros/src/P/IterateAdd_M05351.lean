module
public import P.LipschitzCutoff_M63198

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125
namespace FiniteExponentialSum_1

variable {e : ℝ → ℝ} {η h : ℝ}

theorem log_scale_error_eq_zero (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (log_scale_index η h : ℤ) < |r|) : log_scale_error_1 e h r = 0 := by
  by_contra eva_108
  have hs := he.supp _ eva_108
  have hρ : η / h ≤ (log_scale_index η h : ℝ) := Nat.le_ceil _
  have hr' : (log_scale_index η h : ℝ) < |(r : ℝ)| := by exact_mod_cast hr
  have h_loc_1577 : η < |(r : ℝ)| * h := by
    have := lt_of_le_of_lt hρ hr'
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h_loc_1577
    have := Real.add_one_le_exp ((r : ℝ) * h)
    have := hs.2
    linarith
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h_loc_1577
    have h1 : Real.exp ((r : ℝ) * h) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-η) ≤ 1 / (1 + η) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp η])
    have h3 : 1 / (1 + η) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := hs.1
    linarith

theorem eighth_le_log_error_term (he : LipschitzCutoff η e) (hη : 0 < η) : 1 / 8 ≤ log_error_term e η h := by
  unfold log_error_term
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(log_scale_index η h : ℤ)) (log_scale_index η h) := by
    simp
  have hle := Finset.single_le_sum (f := fun r => log_scale_error_1 e h r) (fun r _ => he.nonneg _) h0
  have h1 : log_scale_error_1 e h 0 = e 1 := by simp [log_scale_error_1]
  have h2 : 1 / 8 ≤ e 1 := he.low 1 (by constructor <;> linarith)
  linarith

theorem log_error_term_pos (he : LipschitzCutoff η e) (hη : 0 < η) : 0 < log_error_term e η h := by
  linarith [eighth_le_log_error_term (h := h) he hη]

theorem log_scale_error_eq_zero_of_not_mem (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) {t j : ℤ}
    (hj : j ∉ Finset.Icc (t - log_scale_index η h) (t + log_scale_index η h)) : log_scale_error_1 e h (t - j) = 0 := by
  apply log_scale_error_eq_zero he hη complex_coordinates hh
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [lt_abs]
  omega

theorem log_window_weight_nonneg (he : LipschitzCutoff η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ log_window_weight e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (log_error_term_pos he hη).le

theorem scaled_error_interval_estimate (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - log_scale_index η h ∨ j₂ + log_scale_index η h ≤ t) : log_window_weight e η h j₁ j₂ t = 0 := by
  unfold log_window_weight
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  apply log_scale_error_eq_zero_of_not_mem he hη complex_coordinates hh
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

theorem iterate_add_3 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    log_window_weight e η h j₁ j₂ t + log_window_weight e η h j₂ j₃ t = log_window_weight e η h j₁ j₃ t := by
  unfold log_window_weight
  rw [← add_div, ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃)]

end FiniteExponentialSum_1
end com_125
