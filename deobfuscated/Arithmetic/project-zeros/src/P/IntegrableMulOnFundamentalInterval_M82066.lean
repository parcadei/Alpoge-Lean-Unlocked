module
public import P.DifferentiableAtJacobianDet_M89238
public import P.ScaleThresholdNonneg_M52437
import P.SignedIndicatorEqAndAbs_M55032

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace Ari_102

private theorem int_101 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by simp)).const_mul d

private theorem integrable_positive_part_sub (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((int_101 d).sub (integrable_const ϑ)).pos_part

theorem scale_threshold_mul {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : scale_threshold_1 d (d * ϑ) = d * scale_threshold_1 1 ϑ := by
  simp only [scale_threshold_1, ← integral_const_mul, mul_max_of_nonneg _ _ hd, mul_zero, mul_sub,
    one_mul]

theorem integral_scale_threshold {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), scale_threshold_1 d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), scale_threshold_1 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_pow two_ne_zero, zero_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).trans (integral_zero ℝ ℝ)
    simp [scale_threshold_1, (mem_Ioi.1 hr).le]
  · have h := congrArg (d * ·) (integral_comp_mul_left_Ioi (scale_threshold_1 d) 0 hd)
    simp only [mul_zero, scale_threshold_mul hd.le, integral_const_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul] at h
    rw [← h]
    ring

theorem tendsto_scale_threshold_difference (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => scale_threshold_1 (ξ * d) (ξ * β - φ) - scale_threshold_1 (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * matrix_scale_bound d β)) := by
  have hs : MeasurableSet {z : ℝ | β ≤ d * z} :=
    measurableSet_le measurable_const (measurable_id.const_mul d)
  rw [show φ * matrix_scale_bound d β = ∫ z, {z | β ≤ d * z}.indicator (fun _ => φ) z ∂gaussianReal 0 1 by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]; rfl]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ z => max (ξ * d * z - (ξ * β - φ)) 0 - max (ξ * d * z - ξ * β) 0) (fun _ => φ)
    (.of_forall fun ξ => ((integrable_positive_part_sub _ _).sub (integrable_positive_part_sub _ _)).aestronglyMeasurable)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ)
    (.of_forall fun z => ?_)).congr fun ξ => ?_
  · have := abs_max_sub_max_le_abs (ξ * d * z - (ξ * β - φ)) (ξ * d * z - ξ * β) 0
    rwa [sub_sub_sub_cancel_left, sub_sub_cancel, abs_of_nonneg hφ, ← Real.norm_eq_abs] at this
  · by_cases h : β ≤ d * z
    · rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h)]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun ξ hξ => ?_)
      have : 0 ≤ ξ * (d * z - β) := mul_nonneg hξ (sub_nonneg.2 h)
      dsimp only
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h)]
      have hu : 0 < β - d * z := by linarith [not_le.1 h]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (φ / (β - d * z))).mono fun ξ hξ => ?_)
      have h₁ : φ ≤ ξ * (β - d * z) := (div_le_iff₀ hu).1 hξ
      dsimp only
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
  · simp only [scale_threshold_1]
    exact integral_sub (integrable_positive_part_sub _ _) (integrable_positive_part_sub _ _)

theorem matrix_scale_bound_zero (β : ℝ) : matrix_scale_bound 0 β = if β ≤ 0 then 1 else 0 := by
  by_cases h : β ≤ 0 <;> simp [matrix_scale_bound, h]

theorem integrable_scale_sub_indicator (d : ℝ) : Integrable fun b => matrix_scale_bound d b - if b < 0 then (1 : ℝ) else 0 :=
  centered_tail_integrable (X := fun z => d * z) (measurable_id.const_mul d) (int_101 d)

theorem integral_scale_bound_sub_indicator (d : ℝ) : ∫ b, (matrix_scale_bound d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_centered_tail_eq_expectation (X := fun z => d * z) (measurable_id.const_mul d)
    (int_101 d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end Ari_102
