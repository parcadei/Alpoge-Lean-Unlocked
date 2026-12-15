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

theorem polynomial_backward_orbit_id : ThresholdIndexedPath id := ⟨monotone_id, 1, fun a => by simp⟩

theorem clamp_orbit (A : ℝ≥0) : ThresholdIndexedPath fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem lipschitz_clamp (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem sq_sub_clamp_eq_sq_excess (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem floor_remainder_mem_icc {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem floor_grid_backward_orbit {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ThresholdIndexedPath fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := floor_remainder_mem_icc hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem dist_comp_sq_eq_integral (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (x : Mri_100 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.exists_computable_theta_level := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [frame_dist_sq_eq_integral, joint_measure_comp, joint_measure_self_eq_diagonal, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_comp_sq_eq_integral_1 {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.exists_computable_theta_level := by
  simpa only [comp_id_1, id_eq] using dist_comp_sq_eq_integral id φ polynomial_backward_orbit_id h x

theorem lipschitz_with_comp {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Mri_100 L → Mri_100 L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, frame_dist_sq_eq_integral, frame_dist_sq_eq_integral, joint_measure_comp, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((fst_mem_lp_two x y).sub (mem_lp_snd x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem lipschitz_scaled_projection (A : ℝ≥0) : LipschitzWith 1 (prime_weight_bound_of_uniform_estimate A : Mri_100 L → Mri_100 L) := by
  rw [show (prime_weight_bound_of_uniform_estimate A : Mri_100 L → Mri_100 L) = comp _ (clamp_orbit A) from funext (prime_weight_eq_comp A _)]
  exact lipschitz_with_comp _ (lipschitz_clamp A)

theorem dist_truncate_sq (A : ℝ≥0) (x : Mri_100 L) : dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.exists_computable_theta_level := by
  rw [prime_weight_eq_comp A (clamp_orbit A), dist_comp_sq_eq_integral_1]
  simp only [sq_sub_clamp_eq_sq_excess]

theorem le_mul_sqrt_measure_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem dist_discretization_le {δ θ : ℝ} (hδ : 0 < δ) (x : Mri_100 L) : dist x (x.modular_transition δ θ hδ) ≤ δ * √(paired_integrals_eq_diagonal L) := by
  rw [modular_transition_eq_comp hδ (floor_grid_backward_orbit hδ θ), ← measure_real_univ x]
  refine le_mul_sqrt_measure_of_ae_bound hδ.le (dist_comp_sq_eq_integral_1 _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := floor_remainder_mem_icc hδ θ a
  rwa [abs_of_nonneg h₁]

theorem dist_le_of_mutual_shift {x y : Mri_100 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.represents_ultralimit_scalar_action δ) (h₂ : y ≤ x.represents_ultralimit_scalar_action δ) :
    dist x y ≤ δ * √(paired_integrals_eq_diagonal L) := by
  have up := ae_le_add_of_filtration_le h₁
  have down := ae_le_add_of_filtration_le h₂
  rw [joint_measure_swap x y] at down
  rw [← pair_measure_univ x y]
  refine le_mul_sqrt_measure_of_ae_bound hδ (frame_dist_sq_eq_integral x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_filtration_approx (x : Mri_100 L) : Tendsto (fun A : ℝ≥0 => prime_weight_bound_of_uniform_estimate A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.exists_computable_theta_level) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.exists_computable_theta_level)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (mem_lp_two_id x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← dist_truncate_sq, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end Mri_100.IntegralBounds_1
end Ari_102
