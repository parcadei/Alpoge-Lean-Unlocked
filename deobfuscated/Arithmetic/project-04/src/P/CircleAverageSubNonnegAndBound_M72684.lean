import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace w_arith.Hyperbolic_1.DifferentialIntegration.measure_bound_of_analytic_estimates_1.AnalyticRestriction

open w_arith.Hyperbolic_1

private lemma second_directional_form_eq_sq_mul (f : ℂ → ℝ) (y : ℂ) (r : ℝ) : mem_weight_subgroup_of_block_diagonal f y (r : ℂ) = r ^ 2 * mem_weight_subgroup_of_block_diagonal f y 1 := by
  have h2 : I • (r : ℂ) = r • (I • (1 : ℂ)) := by simp [mul_comm]
  have h1 : (r : ℂ) = r • (1 : ℂ) := by simp
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h2, h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma continuous_at_second_directional_form {v : ℂ → ℝ} {w : ℂ} (wed_100 : ContDiffAt ℝ 2 v w) :
    ContinuousAt (fun x => mem_weight_subgroup_of_block_diagonal v x 1) w := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ v) w := wed_100.fderiv_right (by norm_num)
  have h0 : ContinuousAt (fderiv ℝ (fderiv ℝ v)) w :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  unfold mem_weight_subgroup_of_block_diagonal
  fun_prop

private lemma measurable_block_weight (v : ℂ → ℝ) : Measurable (fun x => mem_weight_subgroup_of_block_diagonal v x 1) := by
  unfold mem_weight_subgroup_of_block_diagonal
  have h := measurable_fderiv ℝ (fderiv ℝ v)
  have hc : Continuous (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => (L 1 1 + L (I • 1) (I • 1)) / 4) := by fun_prop
  exact hc.measurable.comp h

theorem circle_average_sub_nonneg_and_bound (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (wed_100 : ∀ z ∈ closedBall c ρ, ContDiffAt ℝ 2 v z)
    (h_loc_1296 : ∀ z ∈ closedBall c ρ, 0 ≤ mem_weight_subgroup_of_block_diagonal v z 1) :
    0 ≤ Real.circleAverage v c ρ - v c ∧
    ENNReal.ofReal (Real.circleAverage v c ρ - v c) = ∫⁻ w in ball c ρ,
      ENNReal.ofReal (Real.log (ρ / ‖w - c‖)) * ENNReal.ofReal (2 / Real.pi * mem_weight_subgroup_of_block_diagonal v w 1) := by
  set g : ℂ → ℂ := fun z => (ρ : ℂ) * z + c with hg
  set u : ℂ → ℝ := fun z => v (g z) with hu
  have hgmem : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ closedBall c ρ := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm, hg]
    simp only [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith
  have hgd : ∀ z, HasDerivAt g (ρ : ℂ) z := fun z => by
    have := ((hasDerivAt_id z).const_mul (ρ : ℂ)).add_const c
    rw [mul_one] at this
    exact this
  have hgf : ∀ z, fderiv ℂ g z 1 = ρ := fun z => by
    rw [(hgd z).hasFDerivAt.fderiv]; simp
  have hga : ∀ z, AnalyticAt ℂ g z := fun z =>
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have mem_bot_of_is_algebraic : ContDiff ℝ 2 g := by
    have : ContDiff ℂ 2 g := (contDiff_const.mul contDiff_id).add contDiff_const
    exact this.restrict_scalars ℝ
  have hlu : ∀ z ∈ closedBall (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal u z 1 = ρ ^ 2 * mem_weight_subgroup_of_block_diagonal v (g z) 1 := by
    intro z hz
    have := hL.2.1 ℂ ℂ v g z 1 (wed_100 _ (hgmem z hz)) (hga z)
    rw [show u = v ∘ g from rfl, this, hgf, second_directional_form_eq_sq_mul]
  have huc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z := fun z hz =>
    (wed_100 _ (hgmem z hz)).comp z mem_bot_of_is_algebraic.contDiffAt
  have blo_104 := hG.1 u huc
  have hca : Real.circleAverage u 0 1 = Real.circleAverage v c ρ :=
    (Real.circleAverage_eq_circleAverage_zero_one).symm
  have hu0 : u 0 = v c := by simp [hu, hg]
  rw [hca, hu0] at blo_104
  set k : ℂ → ℝ := fun w => Real.log (ρ / ‖w - c‖) * (2 / Real.pi * mem_weight_subgroup_of_block_diagonal v w 1) with hk
  have hle_124 : ∀ w ∈ closedBall c ρ, 0 ≤ Real.log (ρ / ‖w - c‖) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rcases eq_or_lt_of_le (norm_nonneg (w - c)) with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div h).2 hw)
  have matrix_comparison_of_local_data : ∀ w ∈ ball c ρ, 0 ≤ k w := fun w hw =>
    mul_nonneg (hle_124 w (ball_subset_closedBall hw))
      (mul_nonneg (by positivity) (h_loc_1296 w (ball_subset_closedBall hw)))
  have hmp := measurePreserving_add_left (volume : Measure ℂ) c
  have h_loc_6245 : MeasurableEmbedding (fun x : ℂ => c + x) := (MeasurableEquiv.addLeft c).measurableEmbedding
  have hpre : (fun x : ℂ => c + x) ⁻¹' ball c ρ = ball 0 ρ := by
    ext x; simp [dist_eq_norm]
  have hlo_102 : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * mem_weight_subgroup_of_block_diagonal u z 1 = ∫ w in ball c ρ, k w := by
    have h1 : ∀ z ∈ ball (0 : ℂ) 1,
        2 / Real.pi * (-Real.log ‖z‖) * mem_weight_subgroup_of_block_diagonal u z 1 = ρ ^ 2 * k (c + ρ • z) := by
      intro z hz
      rw [hlu z (ball_subset_closedBall hz)]
      have h_ne_zero_105 : g z = c + ρ • z := by simp [hg, Complex.real_smul, add_comm]
      have hn : ‖c + ρ • z - c‖ = ρ * ‖z‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      simp only [hk, hn, h_ne_zero_105]
      rw [div_mul_cancel_left₀ hρ.ne', Real.log_inv]
      ring
    rw [setIntegral_congr_fun measurableSet_ball h1, integral_const_mul,
      Measure.setIntegral_comp_smul_of_pos volume (fun x => k (c + x)) (ball 0 1) hρ,
      smul_unitBall_of_pos hρ, Complex.finrank_real_complex]
    have trace_bound_of_entry_bounds : ∫ x in ball (0 : ℂ) ρ, k (c + x) = ∫ w in ball c ρ, k w := by
      rw [← hmp.setIntegral_preimage_emb h_loc_6245 k (ball c ρ), hpre]
    rw [trace_bound_of_entry_bounds, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hlo_102] at blo_104
  have hmeas : Measurable k := by
    apply Measurable.mul
    · exact Real.measurable_log.comp (measurable_const.div (measurable_norm.comp (measurable_id.sub measurable_const)))
    · exact measurable_const.mul (measurable_block_weight v)
  obtain ⟨M, hM⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn
    (fun w hw => (continuous_at_second_directional_form (wed_100 w hw)).continuousWithinAt)
  have h_integrable_71 : IntegrableOn k (ball c ρ) := by
    rw [← hmp.integrableOn_comp_preimage h_loc_6245, hpre]
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (by simp) (α := 1) (C := ρ * (2 / Real.pi * M))
      (by simp) ?_ (hmeas.comp h_loc_6245.measurable).aestronglyMeasurable
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
    have hx' : c + x ∈ closedBall c ρ := by
      rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_eq_norm]; simpa using hx.le
    have hlg := hle_124 _ hx'
    simp only [Function.comp, hk, add_sub_cancel_left, Real.rpow_neg_one] at hlg ⊢
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg hlg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have hM' := hM _ hx'
    rw [Real.norm_eq_abs] at hM'
    have first_period_eq : 0 ≤ M := (abs_nonneg _).trans hM'
    rcases eq_or_lt_of_le (norm_nonneg x) with h | h
    · rw [← h, div_zero, Real.log_zero]; simp
    · have hl : Real.log (ρ / ‖x‖) ≤ ρ * ‖x‖⁻¹ := by
        have := Real.log_le_sub_one_of_pos (div_pos hρ h)
        rw [div_eq_mul_inv] at this ⊢; linarith
      calc Real.log (ρ / ‖x‖) * (2 / Real.pi * |mem_weight_subgroup_of_block_diagonal v (c + x) 1|)
          ≤ ρ * ‖x‖⁻¹ * (2 / Real.pi * M) := by
            apply mul_le_mul hl (mul_le_mul_of_nonneg_left hM' (by positivity)) (by positivity)
              (by positivity)
        _ = ρ * (2 / Real.pi * M) * ‖x‖⁻¹ := by ring
  have hnn : 0 ≤ᵐ[volume.restrict (ball c ρ)] k :=
    (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall matrix_comparison_of_local_data)
  refine ⟨blo_104 ▸ setIntegral_nonneg measurableSet_ball matrix_comparison_of_local_data, ?_⟩
  rw [blo_104, ofReal_integral_eq_lintegral_ofReal h_integrable_71 hnn]
  refine setLIntegral_congr_fun measurableSet_ball (fun w hw => ?_)
  exact ENNReal.ofReal_mul (hle_124 w (ball_subset_closedBall hw))

end w_arith.Hyperbolic_1.DifferentialIntegration.measure_bound_of_analytic_estimates_1.AnalyticRestriction
