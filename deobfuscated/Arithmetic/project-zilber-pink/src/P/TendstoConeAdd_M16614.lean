module
public import P.PrimeIdealExtensionStep_M41336

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeWeights_4
open MetricCone weighted_atlas_transform

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] {α : Type*} {l : Filter α}

theorem int_smul_matrix_cancel {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem tendsto_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hc' := NNReal.tendsto_coe.2 hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_triangle _ (c i • x') _).trans_eq
    (by rw [dist_smul_smul_1, measure_lower_bound])) ?_
  simpa using (hc'.mul hx).add ((hc'.sub_const (c' : ℝ)).abs.mul_const (dist x' 0))

theorem tendsto_cone_add [Had_100 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact tendsto_smul tendsto_const_nhds
    (Had_100.tendsto_interval_family hx hy tendsto_const_nhds (fun _ => h) h)
end Cone

theorem tendsto_floor_div_prime_pow (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (tendsto_pow_punctured_zero p)

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem adjoint_preserves_filtration {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) :
    is_bounded_integral_filtration (d.adjoint_sub_eq_smul_imaginary_unit z) R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [Fin_101.MeasurePreservingSubmoduleMap.step_eq_1]
  · exact congrArg _ (h1 a)
  · rw [h2, d.top_valuation_decomposition]
  · rw [h3, d.valuation_transfer_bot]

end Ari_102.PrimeLocalAnalysis.PrimeWeights_4
