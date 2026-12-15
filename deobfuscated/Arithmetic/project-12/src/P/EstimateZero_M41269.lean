module

public import P.MeasurableStepComp_M58672

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace PolynomialMeasures

theorem continuous_pair_orbit_approximation {F G : TranscendentalParameter Λ M → TranscendentalParameter Λ M → ℝ} (hF : Continuous fun p : TranscendentalParameter Λ M × TranscendentalParameter Λ M => F p.1 p.2)
    (hG : Continuous fun p : TranscendentalParameter Λ M × TranscendentalParameter Λ M => G p.1 p.2)
    (h : ∀ f (c c' : FixedPairDecomposition M), F (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f) ≤ G (c.backward_orbit_parameter Λ f) (c'.backward_orbit_parameter Λ f)) (ξ η : TranscendentalParameter Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', mab_100, valuation_aeval_lt_one_iff_specialize⟩ := TranscendentalParameter.exists_eventual_residue_bound ξ η (half_pos hε) 0
  exact ⟨(c.backward_orbit_parameter Λ f, c'.backward_orbit_parameter Λ f), h f c c', (max_le mab_100 valuation_aeval_lt_one_iff_specialize).trans_lt (half_lt_self hε)⟩

theorem le_of_backward_orbit_bounds {F G : TranscendentalParameter Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : FixedPairDecomposition M), F (c.backward_orbit_parameter Λ f) ≤ G (c.backward_orbit_parameter Λ f)) (ξ : TranscendentalParameter Λ M) : F ξ ≤ G ξ :=
  continuous_pair_orbit_approximation (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (z z' : M.F)

theorem estimate_zero : TranscendentalParameter.estimate_of_single_depth_weight s (0 : M.F) ξ = 0 := by simp [TranscendentalParameter.estimate_of_single_depth_weight, Mri_100.filtration_degree, IterateGrowthBounds.scaled_depth_weight_lower_bound]

theorem depth_weight_lipschitz_bound : TranscendentalParameter.estimate_of_single_depth_weight s z ξ - TranscendentalParameter.estimate_of_single_depth_weight s z η ≤ isi_100 z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) ξ - TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) η ≤ dist (z.prime_weight_bound_of_uniform_estimate A) 0 * dist ξ η := fun A =>
    continuous_pair_orbit_approximation (F := fun ξ η => TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) ξ - TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) η)
      (G := fun ξ η => dist (z.prime_weight_bound_of_uniform_estimate A) 0 * dist ξ η)
      (((continuous_truncated_weight s z A).comp continuous_fst).sub ((continuous_truncated_weight s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [estimate_zero, sub_zero] using estimate_difference_le_dist_mul_dist c c' f s (z.prime_weight_bound_of_uniform_estimate A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((tendsto_truncated_weight ξ s z).sub (tendsto_truncated_weight η s z))
    ((z.tendsto_filtration_approx.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_depth_estimate : Continuous (TranscendentalParameter.estimate_of_single_depth_weight s z : TranscendentalParameter Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (isi_100 z) fun ξ η => sub_le_iff_le_add'.1 (depth_weight_lipschitz_bound ξ η s z)).continuous

theorem continuous_fiber_evaluation : Continuous fun ξ : TranscendentalParameter Λ M => ξ.exi_113 s :=
  (LipschitzWith.mk_one fun ξ η => TranscendentalParameter.controlled_differential_dist_le ξ η s).continuous

end PolynomialMeasures
end weighted_atlas_transform
end Ari_102
