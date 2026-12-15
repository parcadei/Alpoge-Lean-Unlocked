import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.TendstoOfFlatValuationTransfer_M58045
import P.IdealCharacterSeriesSummable_M64436

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem exists_dirichlet_growth_bound (hhk : ideal_character_series_continuation) (h_loc_11950 : completed_function_growth_condition) {K : Type} [Field K]
    [NumberField K] (c : IdealCharacterData K) (hc : ¬ c.ideal_character_condition) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = c.ideal_character_series s * c.ideal_character_series_1 s := by
  obtain ⟨⟨ξ, h_diff_10, h_loc_10689, h_ne_zero_246⟩, -⟩ := hhk K c
  obtain ⟨h1, h0⟩ := h_ne_zero_246 hc
  obtain ⟨C₀, hC₀⟩ := h_loc_11950 K c ξ h_diff_10 h_loc_10689
  set g : ℂ → ℂ := dslope ξ 0 with hg
  have hgd : Differentiable ℂ g := by
    rw [← differentiableOn_univ] at h_diff_10 ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 h_diff_10
  have hg1 : g 1 = 0 := by
    rw [hg, dslope_of_ne _ (one_ne_zero), slope_def_field, h1, h0]
    simp
  set F : ℂ → ℂ := dslope g 1 with hF
  have h_diff_80 : Differentiable ℂ F := by
    rw [← differentiableOn_univ] at hgd ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hgd
  have hfac : ∀ s : ℂ, ξ s = s * ((s - 1) * F s) := by
    intro s
    have e1 := sub_smul_dslope_of_zero (f := ξ) (a := 0) h0 s
    have e2 := sub_smul_dslope_of_zero (f := g) (a := 1) hg1 s
    simp only [smul_eq_mul, sub_zero] at e1 e2
    rw [← e1, ← hg, ← e2]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    h_diff_80.continuous.continuousOn
  refine ⟨F, h_diff_80, ⟨|C₀| + |B| + 1, fun s => ?_⟩, fun s hs => ?_⟩
  · have integral_finset : (1 : ℝ) ≤ |C₀| + |B| + 1 := by linarith [abs_nonneg C₀, abs_nonneg B]
    have ht : (0 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hE : (1 : ℝ) ≤ Real.exp ((|C₀| + |B| +    1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith)    ht)
    rcases le_or_gt ‖s‖ 2 with det_eq_weight_two_minor | det_eq_weight_two_minor
    · have := hB s (by rw [mem_closedBall_zero_iff]; exact det_eq_weight_two_minor)
      have hBC : B ≤ |C₀| + |B| + 1 := by linarith [le_abs_self B, abs_nonneg C₀]
      nlinarith
    · have hs1 : 1 ≤ ‖s - 1‖ := by
        have := norm_sub_norm_le s 1
        rw [norm_one] at this
        linarith
      have hnorm : ‖ξ s‖ = ‖s‖ * (‖s - 1‖ * ‖F     s‖) := by
        rw [hfac s, norm_mul, norm_mul]
      have h_loc_23922 : ‖F s‖ ≤ ‖ξ s‖ := by
        rw [hnorm]
        have hp : 1 ≤ ‖s‖ * ‖s - 1‖ := by nlinarith
        nlinarith [norm_nonneg (F s)]
      have h_le_4572 : C₀ ≤ |C₀| + |B| + 1 := by linarith [le_abs_self C₀, abs_nonneg B]
      calc ‖F s‖ ≤ ‖ξ s‖ := h_loc_23922
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 :     ℝ)) := hC₀ s
        _ ≤ (|C₀| + |B| + 1) * Real.exp (C₀ * ‖s‖  ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_le_4572 (Real.exp_pos _).le
        _ ≤ (|C₀| + |B| + 1) * Real.exp ((|C₀|     + |B| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by    linarith)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_le_4572 ht)
  · have hs0 : s ≠ 0 := by
      intro h; rw [h] at hs; simp at hs; linarith
    have hs1 : s - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
    have e := h_loc_10689 s hs
    rw [hfac s] at e
    have : s * (s - 1) * F s = s * (s - 1) * (c.ideal_character_series s * c.ideal_character_series_1 s) := by
      rw [mul_assoc s, e]; ring
    exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) this

end

end is_admissible_shift
end Deduction_1
