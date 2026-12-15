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
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendsto_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (MetricCone.continuous_smul_apply.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem tendsto_cone_add [Had_100 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (continuous_pair_add.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem tendsto_floor_div_prime_pow (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendsto_pow_punctured_zero p)

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem adjoint_preserves_filtration {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) :
    is_bounded_integral_filtration (d.adjoint_sub_eq_smul_imaginary_unit z) R :=
  ⟨fun a => congrArg (d.transfer_invariant_valuation_predicate Unit) (h.1 a), (congrArg (d.transfer_invariant_valuation_predicate Unit) h.2.1).trans (d.top_valuation_decomposition Unit),
    (congrArg (d.transfer_invariant_valuation_predicate Unit) h.2.2).trans (Mri_100.map_bot_eq_bot _ (d.rank_transport_eq Unit))⟩

end Ari_102.PrimeLocalAnalysis.PrimeWeights_4
