module

public import P.DifferentiableAtJacobianDet_M89238
public import P.ScaleThresholdNonneg_M52437
import P.SignedIndicatorEqAndAbs_M55032

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace Ari_102

private theorem int_101 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integrable_positive_part_sub (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((int_101 d).sub (integrable_const ϑ)).sup (integrable_const 0)

theorem scale_threshold_mul {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : scale_threshold_1 d (d * ϑ) = d * scale_threshold_1 1 ϑ := by
  simp only [scale_threshold_1, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]

theorem integral_scale_threshold {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), scale_threshold_1 d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), scale_threshold_1 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [scale_threshold_1, le_of_lt hr]]
    simp
  · have := integral_comp_mul_left_Ioi (scale_threshold_1 d) 0 hd
    simp only [scale_threshold_mul hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']

theorem tendsto_scale_threshold_difference (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => scale_threshold_1 (ξ * d) (ξ * β - φ) - scale_threshold_1 (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * matrix_scale_bound d β)) := by
  have hm : MeasurableSet {z : ℝ | β ≤ d * z} := measurableSet_le measurable_const (by fun_prop)
  simp only [scale_threshold_1, ← integral_sub (integrable_positive_part_sub _ _) (integrable_positive_part_sub _ _)]
  rw [matrix_scale_bound, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((integrable_positive_part_sub _ _).sub (integrable_positive_part_sub _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ * d * z - (ξ * β - φ) - (ξ * d * z - ξ * β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : β ≤ d * z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]

theorem matrix_scale_bound_zero (β : ℝ) : matrix_scale_bound 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [matrix_scale_bound, h]

theorem integrable_scale_sub_indicator (d : ℝ) : Integrable fun b => matrix_scale_bound d b - if b < 0 then (1 : ℝ) else 0 :=
  centered_tail_integrable (by fun_prop) (int_101 d)

theorem integral_scale_bound_sub_indicator (d : ℝ) : ∫ b, (matrix_scale_bound d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_centered_tail_eq_expectation (by fun_prop) (int_101 d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end Ari_102
