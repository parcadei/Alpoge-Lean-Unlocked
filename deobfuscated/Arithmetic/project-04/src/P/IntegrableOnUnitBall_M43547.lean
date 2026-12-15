import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.ContinuousDerivative_6

private def complex_direction_field (D : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ D z 1 : ℂ) - I * (fderiv ℝ D z I : ℂ)

private theorem cont_diff_at_fderiv_of_two {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    ContDiffAt ℝ 1 (fderiv ℝ D) z :=
  hD.fderiv_right (by norm_num)

private theorem cont_diff_at_direction_field {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) : ContDiffAt ℝ 1 (complex_direction_field D) z := by
  have h1 := cont_diff_at_fderiv_of_two hD
  have ha : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w 1 : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  have hb : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w I : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  exact ha.sub (contDiffAt_const.mul hb)

private theorem has_fderiv_at_complex_directional_deriv {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (u : ℂ) :
    HasFDerivAt (fun w => (fderiv ℝ D w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ D) z))) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ D) z := (cont_diff_at_fderiv_of_two hD).differentiableAt (by norm_num)
  exact ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt)

private theorem directional_derivative_complex_field {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    directional_derivative (complex_direction_field D) z 1 = ((2 * mem_weight_subgroup_of_block_diagonal D z 1 : ℝ) : ℂ) := by
  have hsymm := hD.isSymmSndFDerivAt (by simp)
  have h := (has_fderiv_at_complex_directional_deriv hD 1).sub ((has_fderiv_at_complex_directional_deriv hD I).const_mul I)
  have hg : fderiv ℝ (complex_direction_field D) z = _ := h.fderiv
  simp only [directional_derivative, mem_weight_subgroup_of_block_diagonal, hg]
  simp
  rw [hsymm I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ D) z I I : ℂ) / 2) * I_sq

private theorem re_direction_field_mul {D : ℂ → ℝ} (z : ℂ) : (complex_direction_field D z * z).re = fderiv ℝ D z z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have : fderiv ℝ D z z = z.re * fderiv ℝ D z 1 + z.im * fderiv ℝ D z I := by
    rw [congrArg (fderiv ℝ D z) hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, complex_direction_field]
  simp [Complex.mul_re]
  ring

private theorem radial_derivative_nonpos_at_min {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (hz : z ∈ sphere (0 : ℂ) 1)
    (stable_subspace_of_commuting_span : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w) : fderiv ℝ D z z ≤ 0 := by
  have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hloc : IsLocalMinOn D (closedBall (0 : ℂ) 1) z := (show IsMinOn D _ z from stable_subspace_of_commuting_span).isLocalMinOn
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_closedBall 0 1).segment_subset bounded_integral_weighted_coeff (by simp)
  have hdiff : DifferentiableAt ℝ D z := hD.differentiableAt (by norm_num)
  have := hloc.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at this
  linarith

theorem integral_nonpos_of_boundary_zero (hG : analytic_differential_hypothesis_1) {D : ℂ → ℝ} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 D z)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ D z) (house_zero_2 : ∀ z ∈ sphere (0 : ℂ) 1, D z = 0) :
    ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal D z 1 ≤ 0 := by
  have h_loc_11381 := hG.2 (complex_direction_field D) fun z hz => cont_diff_at_direction_field (hD z hz)
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => directional_derivative_complex_field (hD z (ball_subset_closedBall hz))), integral_complex_ofReal,
    integral_const_mul] at h_loc_11381
  have hcont : ContinuousOn (fun z => complex_direction_field D z * z) (sphere (0 : ℂ) 1) := fun z hz =>
    ((cont_diff_at_direction_field (hD z (sphere_subset_closedBall hz))).continuousAt.mul continuousAt_id).continuousWithinAt
  have hint : CircleIntegrable (fun z => complex_direction_field D z * z) 0 1 := hcont.circleIntegrable zero_le_one
  have twisted_real_part_cosine_bound := congrArg Complex.re h_loc_11381
  rw [ofReal_re, re_ofReal_mul, ← reCLM_apply, ← reCLM.circleAverage_comp_comm hint] at twisted_real_part_cosine_bound
  suffices h : Real.pi * Real.circleAverage (reCLM ∘ fun z => complex_direction_field D z * z) 0 1 ≤ 0 by linarith
  apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (reCLM.continuous.comp_continuousOn hcont).circleIntegrable zero_le_one
  · intro z hz
    rw [abs_one] at hz
    have stable_subspace_of_commuting_span : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w := by
      intro w hw
      rw [house_zero_2 z hz]
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact hpos w (mem_ball.2 h)
      · exact (house_zero_2 w (mem_sphere.2 h)).ge
    have := radial_derivative_nonpos_at_min (hD z (sphere_subset_closedBall hz)) hz stable_subspace_of_commuting_span
    simp only [Function.comp_apply, reCLM_apply, re_direction_field_mul]
    linarith

private theorem weight_subgroup_sub {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    mem_weight_subgroup_of_block_diagonal (fun x => u x - w x) z 1 = mem_weight_subgroup_of_block_diagonal u z 1 - mem_weight_subgroup_of_block_diagonal w z 1 := by
  have exi_115 : fderiv ℝ (fun x => u x - w x) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_loc_24253 hwx
    exact fderiv_sub (h_loc_24253.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (cont_diff_at_fderiv_of_two hu).differentiableAt (by norm_num)
  have h_loc_24226 : DifferentiableAt ℝ (fderiv ℝ w) z := (cont_diff_at_fderiv_of_two hw).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  rw [exi_115.fderiv_eq, fderiv_sub hdu h_loc_24226]
  simp only [sub_apply]
  ring

private theorem integrable_on_unit_ball {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => mem_weight_subgroup_of_block_diagonal u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    ((cont_diff_at_fderiv_of_two (hu z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => mem_weight_subgroup_of_block_diagonal u x 1) z := by
    unfold mem_weight_subgroup_of_block_diagonal
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem ball_boundary_comparison (hG : analytic_differential_hypothesis_1) {u w : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z) (hle : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ u z)
    (heq : ∀ z ∈ sphere (0 : ℂ) 1, u z = w z) :
    ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal u z 1 ≤ ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal w z 1 := by
  have h := integral_nonpos_of_boundary_zero hG (D := fun x => u x - w x) (fun z hz => (hu z hz).sub (hw z hz))
    (fun z hz => sub_nonneg.2 (hle z hz)) (fun z hz => sub_eq_zero.2 (heq z hz))
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => weight_subgroup_sub (hu z (ball_subset_closedBall hz)) (hw z (ball_subset_closedBall hz))),
    integral_sub (integrable_on_unit_ball hu) (integrable_on_unit_ball hw)] at h
  linarith

end w_arith.Hyperbolic_1.ContinuousDerivative_6
