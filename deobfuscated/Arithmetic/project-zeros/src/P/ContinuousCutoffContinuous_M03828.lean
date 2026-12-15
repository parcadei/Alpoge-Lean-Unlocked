module

public import Mathlib

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

noncomputable def continuous_cutoff (T v : ℝ) : ℝ :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

noncomputable def continuous_weight (T v : ℝ) : ℝ :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem has_deriv_at_pos_part_cube (z : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have eva_108 : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have exi_115 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq exi_115
    · have exi_115 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun z => z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq exi_115 using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne eva_108 (by fun_prop) (by fun_prop)
  · exact eva_108 z hz

theorem has_deriv_at_cutoff (T v : ℝ) : HasDerivAt (continuous_cutoff T) (continuous_weight T v) v := by
  have combine_arithmetic_bounds : HasDerivAt (fun v => 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((has_deriv_at_pos_part_cube _).comp v combine_arithmetic_bounds).const_mul 4 using 1
  · ext w
    simp [continuous_cutoff, Function.comp]
  · simp only [continuous_weight]
    ring

theorem continuous_cutoff_continuous (T : ℝ) : Continuous (continuous_cutoff T) := by
  unfold continuous_cutoff
  fun_prop

theorem continuous_weight_continuous (T : ℝ) : Continuous (continuous_weight T) := by
  unfold continuous_weight
  fun_prop

theorem cutoff_eq_zero_of_le {T v : ℝ} (h : v ≤ T) : continuous_cutoff T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [continuous_cutoff, max_eq_right h1]

theorem continuous_weight_eq_zero_of_le {T v : ℝ} (h : v ≤ T) : continuous_weight T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [continuous_weight, max_eq_right h1]

theorem exp_cutoff_mem_unit_interval (T v : ℝ) :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos (T - v)]) zero_le_one⟩

theorem continuous_cutoff_bounds (T v : ℝ) : 0 ≤ continuous_cutoff T v ∧ continuous_cutoff T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := exp_cutoff_mem_unit_interval T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold continuous_cutoff; positivity, by unfold continuous_cutoff; linarith⟩

theorem continuous_weight_exp_bounds (T v : ℝ) :
    0 ≤ continuous_weight T v ∧ continuous_weight T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := exp_cutoff_mem_unit_interval T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := Real.exp_pos (T - v)
  refine ⟨by unfold continuous_weight; positivity, ?_⟩
  unfold continuous_weight
  nlinarith

theorem cutoff_difference_le_exp {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ continuous_cutoff t v - continuous_cutoff t' v ∧ continuous_cutoff t v - continuous_cutoff t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := le_max_right _ _
  have harnack_imaginary_part : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have h_loc_14487 : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ analytic_polynomial_condition_of_special_linear hba 3
  simp only [continuous_cutoff]
  constructor <;> nlinarith

theorem continuous_cutoff_add_shift (T u : ℝ) : continuous_cutoff T (u + T) = continuous_cutoff 0 u := by
  simp only [continuous_cutoff]
  ring_nf

theorem continuous_weight_add_shift (T u : ℝ) : continuous_weight T (u + T) = continuous_weight 0 u := by
  simp only [continuous_weight]
  ring_nf

end com_125
