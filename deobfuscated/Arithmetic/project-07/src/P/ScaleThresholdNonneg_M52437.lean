module

public import P.ExistsUniformTraceBound_M64137

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace Ari_102

theorem scale_threshold_nonneg (d ϑ : ℝ) : 0 ≤ scale_threshold_1 d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem threshold_le_gaussian_moment (d ϑ : ℝ) :
    scale_threshold_1 d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [scale_threshold_1, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (.of_forall fun z => ?_)
  refine max_le ?_ (by positivity)
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  linarith [Real.add_one_le_exp (d * z - ϑ)]

theorem tendsto_scale_threshold (d : ℝ) : Tendsto (scale_threshold_1 d) atTop (𝓝 0) := by
  refine squeeze_zero (scale_threshold_nonneg d) (threshold_le_gaussian_moment d) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)

theorem integrable_on_of_le_threshold {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ scale_threshold_1 d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1))
    anti.measurable.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (threshold_le_gaussian_moment d r)

end Ari_102
