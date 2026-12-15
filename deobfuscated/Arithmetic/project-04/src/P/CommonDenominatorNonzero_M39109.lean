import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.AnalyticFunction

open ComplexConjugate

private theorem complex_bilinear_diagonal_expansion (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (x y : ℝ) :
    D (x • (1 : ℂ) + y • I) (x • (1 : ℂ) + y • I) =
      x ^ 2 * D 1 1 + x * y * (D 1 I + D I 1) + y ^ 2 * D I I := by
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply]
  ring

theorem directional_form_eq_norm_sq_mul {u : ℂ → ℝ} {z : ℂ} (c : ℂ) : mem_weight_subgroup_of_block_diagonal u z c = ‖c‖ ^ 2 * mem_weight_subgroup_of_block_diagonal u z 1 := by
  set D := fderiv ℝ (fderiv ℝ u) z
  have hc : c.re • (1 : ℂ) + c.im • I = c := by apply Complex.ext <;> simp
  have hIc : (-c.im) • (1 : ℂ) + c.re • I = I • c := by apply Complex.ext <;> simp
  have h0 : (1 : ℝ) • (1 : ℂ) + (0 : ℝ) • I = 1 := by simp
  have h1 : (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • I = I • (1 : ℂ) := by simp
  have e1 := complex_bilinear_diagonal_expansion D c.re c.im
  have e2 := complex_bilinear_diagonal_expansion D (-c.im) c.re
  have spe_100 := complex_bilinear_diagonal_expansion D 1 0
  have finite_prime_condition_of_max_valuation_diff := complex_bilinear_diagonal_expansion D 0 1
  rw [hc] at e1
  rw [hIc] at e2
  rw [h0] at spe_100
  rw [h1] at finite_prime_condition_of_max_valuation_diff
  simp only [mem_weight_subgroup_of_block_diagonal]
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, Complex.sq_norm, Complex.normSq_apply]
  ring

private def complex_shift (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

private theorem common_denominator_nonzero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 + conj a * z ≠ 0 := by
  intro h
  have h' : conj a * z = -1 := by linear_combination h
  have h'' := congrArg norm h'
  simp only [norm_mul, Complex.norm_conj, norm_neg, norm_one] at h''
  have : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  linarith

private theorem disc_transform_norm_sq_sub_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖complex_shift a z‖ ^ 2 - 1 = (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have hd := common_denominator_nonzero ha hz
  have hd' : ‖1 + conj a * z‖ ^ 2 ≠ 0 := by positivity
  rw [complex_shift, norm_div, div_pow, eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem disk_map_norm_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖complex_shift a z‖ ≤ 1 := by
  have h := disc_transform_norm_sq_sub_one ha hz
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have : ‖complex_shift a z‖ ^ 2 - 1 ≤ 0 := h ▸ div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  nlinarith [norm_nonneg (complex_shift a z)]

private theorem disk_map_norm_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖complex_shift a z‖ < 1 := by
  have h := disc_transform_norm_sq_sub_one ha hz.le
  have hd := common_denominator_nonzero ha hz.le
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have hpos : 0 < ‖1 + conj a * z‖ ^ 2 := by positivity
  have : ‖complex_shift a z‖ ^ 2 - 1 < 0 := h ▸ div_neg_of_neg_of_pos hnum hpos
  nlinarith [norm_nonneg (complex_shift a z)]

private theorem disk_map_norm_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖complex_shift a z‖ = 1 := by
  have h := disc_transform_norm_sq_sub_one ha hz.le
  rw [hz] at h
  have h2 : ‖complex_shift a z‖ ^ 2 = 1 ^ 2 := by
    have : (1 ^ 2 - 1 : ℝ) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 = 0 := by simp
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2

private theorem analytic_at_of_norm_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (complex_shift a) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w + a) z := analyticAt_id.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun w : ℂ => 1 + conj a * w) z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact h1.div h2 (common_denominator_nonzero ha hz)

theorem closed_ball_bound_of_sphere_bound (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) {u : ℂ → ℝ} {M : ℝ}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) (h_loc_1296 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ mem_weight_subgroup_of_block_diagonal u z 1)
    (hM : ∀ z ∈ sphere (0 : ℂ) 1, u z ≤ M) : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≤ M := by
  intro a complex_structure_intertwine_map
  rw [mem_closedBall_zero_iff] at complex_structure_intertwine_map
  rcases complex_structure_intertwine_map.lt_or_eq with ha | ha
  swap
  · exact hM a (mem_sphere_zero_iff_norm.2 ha)
  set φ := complex_shift a with hφ
  have is_unit_of_matrix_base_change : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (disk_map_norm_le_one ha (mem_closedBall_zero_iff.1 hz))
  have finite_group_eq : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (u ∘ φ) z := fun z hz =>
    (hu (φ z) (is_unit_of_matrix_base_change z hz)).comp z
      ((analytic_at_of_norm_le_one ha (mem_closedBall_zero_iff.1 hz)).contDiffAt.restrict_scalars ℝ)
  have h_loc_10702 := hG.1 (u ∘ φ) finite_group_eq
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * mem_weight_subgroup_of_block_diagonal (u ∘ φ) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' := mem_ball_zero_iff.1 hz
    have hzC : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have exh_100 : 0 ≤ -Real.log ‖z‖ := neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) hz'.le)
    have hcomp : mem_weight_subgroup_of_block_diagonal (u ∘ φ) z 1 = mem_weight_subgroup_of_block_diagonal u (φ z) (fderiv ℂ φ z 1) :=
      hL.2.1 ℂ ℂ u φ z 1 (hu (φ z) (is_unit_of_matrix_base_change z hzC)) (analytic_at_of_norm_le_one ha hz'.le)
    have h_loc_9611 : 0 ≤ mem_weight_subgroup_of_block_diagonal (u ∘ φ) z 1 := by
      rw [hcomp, directional_form_eq_norm_sq_mul]
      exact mul_nonneg (by positivity)
        (h_loc_1296 (φ z) (mem_ball_zero_iff.2 (disk_map_norm_lt_one ha hz')))
    have : 0 ≤ 2 / Real.pi := by positivity
    positivity
  have h_loc_16330 : Real.circleAverage (u ∘ φ) 0 1 ≤ M := by
    refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
    · exact ContinuousOn.circleIntegrable zero_le_one fun z hz =>
        (finite_group_eq z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [abs_one] at hz
      exact hM (φ z) (mem_sphere_zero_iff_norm.2
        (disk_map_norm_eq_one ha (mem_sphere_zero_iff_norm.1 hz)))
  have h0 : (u ∘ φ) 0 = u a := by simp [hφ, complex_shift]
  linarith

end w_arith.Hyperbolic_1.AnalyticFunction
