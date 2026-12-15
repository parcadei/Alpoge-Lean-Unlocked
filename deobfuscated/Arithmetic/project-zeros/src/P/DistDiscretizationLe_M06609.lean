module

public import P.BoundOfDisjointPrimeSupports_M79233
public import P.FrameDistSqEqIntegral_M53332

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100.IntegralBounds_1
variable {L : Type*} [CompleteValuedLattice L]

theorem polynomial_backward_orbit_id : ThresholdIndexedPath id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem lipschitz_clamp (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem clamp_orbit (A : ℝ≥0) : ThresholdIndexedPath fun a => max (-A) (min A a) := by
  refine ⟨fun a b h => by gcongr, 1, fun a => ?_⟩
  have := (lipschitz_clamp A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem sq_sub_clamp_eq_sq_excess (A : ℝ≥0) (a : ℝ) :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem floor_remainder_mem_icc {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem floor_grid_backward_orbit {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ThresholdIndexedPath fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := floor_remainder_mem_icc hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

theorem dist_comp_sq_eq_integral (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (x : Mri_100 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.exists_computable_theta_level := by
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ => (a, a) := measurable_id.prodMk measurable_id
  rw [frame_dist_sq_eq_integral, joint_measure_comp, joint_measure_self_eq_diagonal, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

theorem dist_comp_sq_eq_integral_1 {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.exists_computable_theta_level := by
  simpa [comp_id_1] using dist_comp_sq_eq_integral id φ polynomial_backward_orbit_id h x

theorem lipschitz_with_comp {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Mri_100 L → Mri_100 L) := by
  refine .of_dist_le_mul fun x y => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [frame_dist_sq_eq_integral, joint_measure_comp, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, frame_dist_sq_eq_integral, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    (((fst_mem_lp_two x y).sub (mem_lp_snd x y)).integrable_sq.const_mul _) (ae_of_all _ fun p => ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem lipschitz_scaled_projection (A : ℝ≥0) : LipschitzWith 1 (prime_weight_bound_of_uniform_estimate A : Mri_100 L → Mri_100 L) := by
  rw [show (prime_weight_bound_of_uniform_estimate A : Mri_100 L → Mri_100 L) = comp _ (clamp_orbit A) from funext (prime_weight_eq_comp A _)]
  exact lipschitz_with_comp _ (lipschitz_clamp A)

theorem dist_truncate_sq (A : ℝ≥0) (x : Mri_100 L) :
    dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.exists_computable_theta_level := by
  rw [prime_weight_eq_comp A (clamp_orbit A) x, dist_comp_sq_eq_integral_1]
  exact integral_congr_ae (ae_of_all _ fun a => sq_sub_clamp_eq_sq_excess A a)

theorem le_mul_sqrt_measure_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem dist_discretization_le {δ θ : ℝ} (hδ : 0 < δ) (x : Mri_100 L) :
    dist x (x.modular_transition δ θ hδ) ≤ δ * √(paired_integrals_eq_diagonal L) := by
  rw [modular_transition_eq_comp hδ (floor_grid_backward_orbit hδ θ), ← measure_real_univ x]
  exact le_mul_sqrt_measure_of_ae_bound hδ.le (dist_comp_sq_eq_integral_1 _ x) (ae_of_all _ fun a =>
    abs_le.2 ⟨by linarith [(floor_remainder_mem_icc hδ θ a).1], (floor_remainder_mem_icc hδ θ a).2⟩)

theorem dist_le_of_mutual_shift {x y : Mri_100 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.represents_ultralimit_scalar_action δ)
    (h₂ : y ≤ x.represents_ultralimit_scalar_action δ) : dist x y ≤ δ * √(paired_integrals_eq_diagonal L) := by
  have h : ∀ᵐ p ∂theta_add_two_smul x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (joint_measure_swap x y ▸ ae_le_add_of_filtration_le h₂)
  rw [← pair_measure_univ x y]
  exact le_mul_sqrt_measure_of_ae_bound hδ (frame_dist_sq_eq_integral x y) (((ae_le_add_of_filtration_le h₁).and h).mono fun p hp =>
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

theorem tendsto_filtration_approx (x : Mri_100 L) : Tendsto (fun A : ℝ≥0 => prime_weight_bound_of_uniform_estimate A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 => ∫ a, max (|a| - A) 0 ^ 2 ∂x.exists_computable_theta_level) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.exists_computable_theta_level) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) => max (|a| - A) 0 ^ 2) (f := fun _ => (0 : ℝ))
      (fun a : ℝ => a ^ 2) (.of_forall fun A => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A => ae_of_all _ fun a => ?_) (mem_lp_two_id x).integrable_sq
      (ae_of_all _ fun a => ?_)
    · simpa only [integral_zero] using this
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA => ?_)
      simp [Real.toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← dist_truncate_sq, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end Mri_100.IntegralBounds_1
end Ari_102
