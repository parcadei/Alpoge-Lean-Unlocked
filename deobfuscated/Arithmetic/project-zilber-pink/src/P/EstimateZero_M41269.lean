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
  obtain ⟨f, -, c, c', hc, hc'⟩ := TranscendentalParameter.exists_eventual_residue_bound ξ η (half_pos hε) 0
  exact ⟨(c.backward_orbit_parameter Λ f, c'.backward_orbit_parameter Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

theorem le_of_backward_orbit_bounds {F G : TranscendentalParameter Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : FixedPairDecomposition M), F (c.backward_orbit_parameter Λ f) ≤ G (c.backward_orbit_parameter Λ f)) (ξ : TranscendentalParameter Λ M) : F ξ ≤ G ξ :=
  continuous_pair_orbit_approximation (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (z z' : M.F)

theorem estimate_zero : TranscendentalParameter.estimate_of_single_depth_weight s (0 : M.F) ξ = 0 := by
  have hc : TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ (0 : M.F) = 0 := gauge_eq_zero_iff.1 (by rw [← TranscendentalParameter.integrality_invariant_under_modification_1 _ s, TranscendentalParameter.recover_lattice_coordinate, prime_local_map_zero])
  have h0 (x : IterateGrowthBounds Λ M) : IterateGrowthBounds.estimate_of_single_depth_weight s (0 : M.F) x = 0 := le_antisymm
    (by simpa [bilinear_form_zero_right] using weight_le_bilinear_form s 0 x)
    (by simpa [hc, bilinear_form_zero_right] using orbit_estimate_le_weight s 0 x)
  simp [TranscendentalParameter.estimate_of_single_depth_weight, Mri_100.filtration_degree, h0]

theorem depth_weight_lipschitz_bound : TranscendentalParameter.estimate_of_single_depth_weight s z ξ - TranscendentalParameter.estimate_of_single_depth_weight s z η ≤ isi_100 z * dist ξ η := by
  have clip (A : ℝ≥0) : TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) ξ - TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) η ≤ isi_100 (z.prime_weight_bound_of_uniform_estimate A) * dist ξ η := by
    refine continuous_pair_orbit_approximation (F := fun ξ η => TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) ξ - TranscendentalParameter.estimate_of_single_depth_weight s (z.prime_weight_bound_of_uniform_estimate A) η)
      (G := fun ξ η => isi_100 (z.prime_weight_bound_of_uniform_estimate A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' => ?_) ξ η
    · exact ((continuous_truncated_weight s z A).comp continuous_fst).sub
        ((continuous_truncated_weight s z A).comp continuous_snd)
    · have q := estimate_difference_le_dist_mul_dist (Λ := Λ) c c' f s (z.prime_weight_bound_of_uniform_estimate A) 0
      rwa [estimate_zero, estimate_zero, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((tendsto_truncated_weight ξ s z).sub (tendsto_truncated_weight η s z))
    (((Mri_100.tendsto_filtration_approx z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_depth_estimate : Continuous (TranscendentalParameter.estimate_of_single_depth_weight s z : TranscendentalParameter Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (isi_100 z).toNNReal) fun ξ η => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (matrix_norm_nonneg z)]
  exact ⟨depth_weight_lipschitz_bound ξ η s z, dist_comm ξ η ▸ depth_weight_lipschitz_bound η ξ s z⟩

theorem continuous_fiber_evaluation : Continuous fun ξ : TranscendentalParameter Λ M => ξ.exi_113 s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => by simpa using TranscendentalParameter.controlled_differential_dist_le ξ η s).continuous

end PolynomialMeasures
end weighted_atlas_transform
end Ari_102
