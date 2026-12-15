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
  simpa [Real.norm_eq_abs, sq_abs] using (mem_lp_two_id x).integrable_sq

theorem uniform_estimate_sq_eq_integral (A : ℝ≥0) (x : Mri_100 L) : dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ a, eventually_common_zero_condition A a ∂x.exists_computable_theta_level := by
  simpa [eventually_common_zero_condition, Real.norm_eq_abs] using Mri_100.dist_truncate_sq A x

theorem comp_level_eq_map {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) (x : Mri_100 L) : (comp φ h x).exists_computable_theta_level = x.exists_computable_theta_level.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [Mri_100.exists_computable_theta_level]
  rw [joint_measure_comp φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem dist_comp_truncation_le {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|))
    (A : ℝ≥0) (x : Mri_100 L) :
    dist (comp φ h x) ((comp φ h x).prime_weight_bound_of_uniform_estimate (K * (1 + A))) ≤ K * dist x (x.prime_weight_bound_of_uniform_estimate A) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, uniform_estimate_sq_eq_integral, uniform_estimate_sq_eq_integral, comp_level_eq_map, ← integral_const_mul,
    integral_map h.mono.measurable.aemeasurable (continuous_common_zero_function _).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => by simp only [eventually_common_zero_condition]; positivity)
    ((integrable_of_second_moment (integrable_squared_norm x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [eventually_common_zero_condition, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  push_cast
  nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]

theorem filtered_submodule_coordinate_bound {x : Mri_100 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : BoundedFiltration x R :=
  exists_constant_step_bounds.2 ⟨h₁, h₂⟩

theorem bounded_filtration_sum {x y : Mri_100 L} {R R' : ℝ} (hx : BoundedFiltration x R) (hy : BoundedFiltration y R') :
    BoundedFiltration (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := exists_constant_step_bounds.1 hx
  obtain ⟨hy₁, hy₂⟩ := exists_constant_step_bounds.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique ((le_of_eq ?_).trans (box_mono_2 (L := L) hx₁ hy₁ a))
    rw [add_const_eq_scalar_action, shift_step, const_step_eq_top (by linarith)]
  · refine le_bot_iff.1 ((box_mono_2 (L := L) hx₂ hy₂ a).trans (le_of_eq ?_))
    rw [add_const_eq_scalar_action, shift_step, const_step_eq_bot_of_lt (by linarith)]

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {x y : ∀ i, Mri_100 (L i)}

def ultrafilter_family_condition (𝒰 : Ultrafilter I) (x : ∀ i, Mri_100 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε

namespace ultrafilter_family_condition

theorem scale_radius_of_rounded_steps {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), BoundedFiltration (x i) R) : ultrafilter_family_condition 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).truncate_normalized_eq, dist_self]
  exact hε.le

theorem limit_model_of_dist_div_tendsto_zero (h : ∀ ε > 0, ∃ y, ultrafilter_family_condition 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    ultrafilter_family_condition 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 3) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 3) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : dist ((y i).prime_weight_bound_of_uniform_estimate A) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ dist (x i) (y i) := by
    simpa [dist_comm] using (lipschitz_scaled_projection (L := L i) A).dist_le_mul (y i) (x i)
  linarith [dist_triangle4 (x i) (y i) ((y i).prime_weight_bound_of_uniform_estimate A) ((x i).prime_weight_bound_of_uniform_estimate A)]

theorem congr (hx : ultrafilter_family_condition 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : ultrafilter_family_condition 𝒰 y := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  exact ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

theorem ultrafilter_family_condition_congr {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {x' : ∀ i, Mri_100 (L' i)} (hx : ultrafilter_family_condition 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).exists_computable_theta_level = (x i).exists_computable_theta_level) : ultrafilter_family_condition 𝒰 x' := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  refine ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le ?_ h₁⟩
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, uniform_estimate_sq_eq_integral, uniform_estimate_sq_eq_integral, h₂]

theorem ultrafilter_condition_of_eventually_eq {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).exists_computable_theta_level = μ) : ultrafilter_family_condition 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : ultrafilter_family_condition 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_dist_approx_zero (x i₀))).2 ε hε).exists
    exact ⟨n, Eventually.of_forall fun _ => by simpa using hn.le⟩
  exact ultrafilter_family_condition_congr hc (h.mono fun i hi => hi.trans hi₀.symm)

theorem exists_common_number_field_extension {ι : Type*} (s : Finset ι) {z : ι → ∀ i, Mri_100 (L i)}
    (h : ∀ k ∈ s, ultrafilter_family_condition 𝒰 (z k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_projection_le_twice_of_le (z k i) (Finset.le_sup (f := A) hk)]

theorem exi_114 (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).prime_weight_bound_of_uniform_estimate A) ≤ ε ∧ dist (y i) ((y i).prime_weight_bound_of_uniform_estimate A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · linarith [dist_projection_le_twice_of_le (x i) (le_max_left A B)]
  · linarith [dist_projection_le_twice_of_le (y i) (le_max_right A B)]

theorem comp (hx : ultrafilter_family_condition 𝒰 x) {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) : ultrafilter_family_condition 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.finrank_span_aeval_le
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (dist_comp_truncation_le h hK A (x i)).trans ?_⟩
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : ultrafilter_family_condition 𝒰 x) (hy : ultrafilter_family_condition 𝒰 y) : ultrafilter_family_condition 𝒰 fun i => x i ⊞₂ y i := by
  refine limit_model_of_dist_div_tendsto_zero fun ε hε => ?_
  obtain ⟨A, hA⟩ := exi_114 hx hy (half_pos hε)
  refine ⟨fun i => (x i).prime_weight_bound_of_uniform_estimate A ⊞₂ (y i).prime_weight_bound_of_uniform_estimate A,
    scale_radius_of_rounded_steps (R := A + A) (Eventually.of_forall fun i =>
      bounded_filtration_sum (bounded_filtration_truncate _ _) (bounded_filtration_truncate _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (dist_translate_scaled_sum _ _ _ _).trans (by linarith)⟩

end ultrafilter_family_condition
end Ari_102.ContinuousIntegration_3
