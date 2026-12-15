module
public import P.RationalUltrascale_M24752

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales

open com_125

theorem rational_ultrascale_bounds (sc : RationalUltrascale) : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  exact h7.trans (sc.exists_computable_growth_exponent P hP).2

theorem admissible_scale_of_le {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hcc : c ≤ c') (h : AdmissibleScale c' sc g sc.T) :
    AdmissibleScale c sc g sc.T := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hme_102 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hcc
  have ten_101 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0, h0]
    · have h_loc_22088 : sc.T ≤ g.β := le_trans (le_self_pow₀ hT (by omega)) h3
      have h_loc_21736 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
      exact pow_le_pow_right₀ h_loc_21736 hcc
  refine ⟨h1, h2, hme_102.trans h3, ten_101.trans h4, ten_101.trans h5, abv_100, ?_, h_loc_9582⟩
  intro P hP
  obtain ⟨hP1, hP2⟩ := h7 P hP
  refine ⟨hP1, hP2.trans ?_⟩
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos adj_101 c) hme_102
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem finite_measure_scale_bounds_mono {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hcc : c ≤ c') (h : FiniteMeasureScaleBounds c' sc g) : FiniteMeasureScaleBounds c sc g := by
  obtain ⟨⟨he, hβ⟩, hw⟩ := h
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  exact ⟨⟨he.trans (inv_anti₀ (pow_pos adj_101 c) (pow_le_pow_right₀ hT hcc)), hβ⟩, admissible_scale_of_le hcc hw⟩

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales
