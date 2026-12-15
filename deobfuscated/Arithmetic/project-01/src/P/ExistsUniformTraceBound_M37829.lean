module

public import P.ExistsConstantStepBounds_M81629
public import P.EventuallyCommonZeroCondition_M52418

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.ContinuousIntegration_3
universe u
open MetricCone Mri_100

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_squared_norm (x : Mri_100 L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.exists_computable_theta_level := by
  simpa only [Real.norm_eq_abs, sq_abs] using (mem_lp_two_id x).integrable_sq

theorem uniform_estimate_sq_eq_integral (A : ℝ≥0) (x : Mri_100 L) : dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ a, eventually_common_zero_condition A a ∂x.exists_computable_theta_level := dist_truncate_sq A x

theorem comp_level_eq_map {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : (comp φ h x).exists_computable_theta_level = x.exists_computable_theta_level.map φ := by
  have hm := h.mono.measurable
  rw [exists_computable_theta_level, joint_measure_comp, ← map_fst_joint_measure x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem dist_comp_truncation_le {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : Mri_100 L) : dist (comp φ h x) ((comp φ h x).prime_weight_bound_of_uniform_estimate (K * (1 + A))) ≤ K * dist x (x.prime_weight_bound_of_uniform_estimate A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, uniform_estimate_sq_eq_integral, uniform_estimate_sq_eq_integral, comp_level_eq_map,
    integral_map h.mono.measurable.aemeasurable (continuous_common_zero_function _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable_of_second_moment (integrable_squared_norm x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [eventually_common_zero_condition, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem filtered_submodule_coordinate_bound {x : Mri_100 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : BoundedFiltration x R :=
  exists_constant_step_bounds.2 ⟨h₁, h₂⟩

theorem bounded_filtration_sum {x y : Mri_100 L} {R R' : ℝ} (hx : BoundedFiltration x R) (hy : BoundedFiltration y R') : BoundedFiltration (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : Mri_100 L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [add_const_eq_scalar_action, ← scalar_action_preserves_constants, shift_shift_1, scalar_action_preserves_constants]
  refine filtered_submodule_coordinate_bound ?_ ?_
  · rw [neg_add, ← sum]; exact box_mono_2 (exists_constant_step_bounds.1 hx).1 (exists_constant_step_bounds.1 hy).1
  · rw [← sum]; exact box_mono_2 (exists_constant_step_bounds.1 hx).2 (exists_constant_step_bounds.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {x y : ∀ i, Mri_100 (L i)}

def ultrafilter_family_condition (𝒰 : Ultrafilter I) (x : ∀ i, Mri_100 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε

namespace ultrafilter_family_condition

theorem scale_radius_of_rounded_steps {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), BoundedFiltration (x i) R) : ultrafilter_family_condition 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).truncate_normalized_eq, dist_self]; exact hε.le⟩

theorem limit_model_of_dist_div_tendsto_zero (h : ∀ ε > 0, ∃ y, ultrafilter_family_condition 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : ultrafilter_family_condition 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, mab_100⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (mab_100.and hA).mono fun i hi => ?_⟩
  linarith [dist_truncation_le_twice_1 (x := x i) (bounded_filtration_truncate (y i) A), dist_triangle (x i) (y i) ((y i).prime_weight_bound_of_uniform_estimate A),
    hi.1, hi.2]

theorem congr (hx : ultrafilter_family_condition 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : ultrafilter_family_condition 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem ultrafilter_family_condition_congr {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {x' : ∀ i, Mri_100 (L' i)} (hx : ultrafilter_family_condition 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).exists_computable_theta_level = (x i).exists_computable_theta_level) : ultrafilter_family_condition 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_truncate_sq, dist_truncate_sq, hi.2])) hi.1

theorem ultrafilter_condition_of_eventually_eq {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).exists_computable_theta_level = μ) : ultrafilter_family_condition 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_filtration_approx (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_truncate_sq, dist_truncate_sq, hi, hj])

theorem exists_common_number_field_extension {ι : Type*} (s : Finset ι) {z : ι → ∀ i, Mri_100 (L i)} (h : ∀ k ∈ s, ultrafilter_family_condition 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_projection_le_twice_of_le (z k i) (Finset.le_sup (f := A) hk)]

theorem exi_114 (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε ∧ dist (y i) ((y i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_common_number_field_extension Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : ultrafilter_family_condition 𝒰 x) {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) : ultrafilter_family_condition 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.finrank_span_aeval_le
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (dist_comp_truncation_le h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).prime_weight_bound_of_uniform_estimate A)]

theorem box (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) : ultrafilter_family_condition 𝒰 fun i => x i ⊞₂ y i := by
  refine limit_model_of_dist_div_tendsto_zero fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.exi_114 hy (half_pos hε)
  refine ⟨fun i => (x i).prime_weight_bound_of_uniform_estimate A ⊞₂ (y i).prime_weight_bound_of_uniform_estimate A, scale_radius_of_rounded_steps (.of_forall fun i =>
    bounded_filtration_sum (bounded_filtration_truncate _ A) (bounded_filtration_truncate _ A)), hA.mono fun i hi => (dist_translate_scaled_sum _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end ultrafilter_family_condition
end Ari_102.ContinuousIntegration_3
