module
public import P.BoundedAdjointLattice_M95141

@[expose] public section

namespace Corollaries_1

open Real

private theorem norm_complex_gamma_le_real_gamma {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem norm_gamma_le_shift {w : ℂ} (hw : 1 ≤ |w.im|) (n : ℕ) :
    ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have has_fderiv_at_im_of_has_deriv_at : (w + n).im = w.im := by simp
    have h1 : 1 ≤ ‖w + n‖ := hw.trans (has_fderiv_at_im_of_has_deriv_at ▸ Complex.abs_im_le_norm (w + n))
    have eva_108 : w + n ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      norm_num at h1
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ eva_108, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) h1

private theorem norm_sin_le_exp_abs_im_1 (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using neg_le_abs z.im)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h3 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

private theorem norm_inv_gamma_le_exp_1 {s : ℂ} (h0 : 0 ≤ s.re) (h12 : s.re ≤ 12)
    (has_fderiv_at_im_of_has_deriv_at : 1 ≤ |s.im|) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ Real.Gamma 14 * Real.exp (π * |s.im|) := by
  have eva_108 : s.im ≠ 0 := by
    intro h
    rw [h, abs_zero] at has_fderiv_at_im_of_has_deriv_at
    norm_num at has_fderiv_at_im_of_has_deriv_at
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm => eva_108 (by simp [hm])
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_mem_2166 : Complex.sin (π * s) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    apply eva_108
    have hk' : s = k := by
      apply mul_left_cancel₀ hpi
      rw [hk]
      ring
    simp [hk']
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have hinv : (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin (π * s) / π := by
    have h1 : Complex.Gamma (1 - s) = π / Complex.sin (π * s) / Complex.Gamma s := by
      rw [← hrefl]
      field_simp
    rw [h1]
    field_simp
  have hshift : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma 14 := by
    have hw : 1 ≤ |(1 - s).im| := by simpa using has_fderiv_at_im_of_has_deriv_at
    refine (norm_gamma_le_shift hw 13).trans ?_
    have twisted_real_part_cosine_bound : (1 - s + (13 : ℕ)).re = 14 - s.re := by
      simp
      ring
    refine (norm_complex_gamma_le_real_gamma (by rw [twisted_real_part_cosine_bound]; linarith)).trans ?_
    rw [twisted_real_part_cosine_bound]
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith) (by simp; norm_num)
      (by linarith)
  have h_le_4860 : ‖Complex.sin (π * s)‖ ≤ Real.exp (π * |s.im|) := by
    refine (norm_sin_le_exp_abs_im_1 _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ Real.pi_pos]
  have h_le_4985 : 0 ≤ Real.Gamma 14 := (Real.Gamma_pos_of_pos (by norm_num)).le
  calc ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖
      ≤ Real.Gamma 14 * Real.exp (π * |s.im|) := mul_le_mul hshift h_le_4860 (norm_nonneg _) h_le_4985
    _ ≤ Real.Gamma 14 * Real.exp (π * |s.im|) * π := by
      have := Real.pi_gt_three
      have : 0 ≤ Real.Gamma 14 * Real.exp (π * |s.im|) := mul_nonneg h_le_4985 (Real.exp_pos _).le
      nlinarith

private theorem inv_gamma_bounded_on_rectangle :
    ∃ B : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → |s.im| ≤ 1 → ‖(Complex.Gamma s)⁻¹‖ ≤ B := by
  set S : Set ℂ := {s | 0 ≤ s.re} ∩ {s | s.re ≤ 12} ∩ {s | |s.im| ≤ 1} with hS
  have hclosed : IsClosed S :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 13)).subset fun s hs => ?_
    obtain ⟨⟨h0, h12⟩, h1⟩ := hs
    simp only [Set.mem_ofPred_eq] at h0 h12 h1
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg h0]
    linarith
  obtain ⟨B, hB⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  exact ⟨B, fun s h0 h12 h1 => hB s ⟨⟨h0, h12⟩, h1⟩⟩

theorem complex_integral_condition_holds : elliptic_l_series_bound := by
  obtain ⟨B, hB⟩ := inv_gamma_bounded_on_rectangle
  set K : ℝ := max (max B (Real.Gamma 14)) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have h_loc_13761 : 0 < K := by linarith
  have h_loc_23058 : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨π + Real.log K, fun s h0 h12 => ?_⟩
  have ht := abs_nonneg s.im
  have hpi := Real.pi_pos
  rcases le_or_gt |s.im| 1 with h1 | h1
  · refine (hB s h0 h12 h1).trans ?_
    calc B ≤ K := (le_max_left _ _).trans (le_max_left _ _)
      _ = Real.exp (Real.log K) := (Real.exp_log h_loc_13761).symm
      _ ≤ Real.exp ((π + Real.log K) * (1 + |s.im|)) :=
        Real.exp_le_exp.mpr (by nlinarith)
  · refine (norm_inv_gamma_le_exp_1 h0 h12 h1.le).trans ?_
    calc Real.Gamma 14 * Real.exp (π * |s.im|) ≤ K * Real.exp (π * |s.im|) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (Real.exp_pos _).le
      _ = Real.exp (Real.log K + π * |s.im|) := by
          rw [Real.exp_add, Real.exp_log h_loc_13761]
      _ ≤ Real.exp ((π + Real.log K) * (1 + |s.im|)) :=
        Real.exp_le_exp.mpr (by nlinarith)

end Corollaries_1
