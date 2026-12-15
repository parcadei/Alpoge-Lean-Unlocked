module
public import P.MeasurableBoundedWeightedSum_M94128

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.ContinuousPrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

theorem witt_matrix_estimate (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, measurable_bounded_on_fundamental_interval p γ → AlgebraicCoordinateData B γ (y v)) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bounded_on_fundamental_interval p (d v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0, (∀ v, measurable_bounded_on_fundamental_interval p (d' v)) ∧ (∀ v, measurable_bounded_on_fundamental_interval p (c' v)) ∧
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ δ * p ∧ |(c' v μ : ℝ) - c v μ| ≤ δ * p) ∧
      isi_100 (real_place_factor p N (fun v => (polynomial_expression_bound_map_of_monomials B (d' v) v ⊞₂ V B (c' v)) ⊞₂ y v) s) ^ 2 =
        ∫ μ, projective_weight_sum_3 N d' c' μ ∂B.m + isi_100 (real_place_factor p N y s) ^ 2 := by
  classical
  choose h_arg_8809 nd h_loc_24204 hd' using fun v => exists_measurable_bounded_approximation (hd v) hδ
  choose h_loc_10808 not_countable_image_ball h_loc_20864 hc' using fun v => exists_measurable_bounded_approximation (hc v) hδ
  let π : ℝ → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) := fun μ => (fun v => h_arg_8809 v μ, fun v => h_loc_10808 v μ)
  have hπ : Measurable π := (Measurable.of_eval fun v => h_loc_24204 v).prodMk (Measurable.of_eval fun v => h_loc_20864 v)
  let γ : (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ → ℝ≥0 := fun i =>
    (π ⁻¹' {i}).indicator Real.toNNReal
  have hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i) := fun i => measurable_bounded_on_fundamental_interval.analytic_at_matrix_of.ind_100 (hπ (measurableSet_singleton i))
  have hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0 := by
    intro i j hij μ
    by_cases hμ : π μ = i
    · have hj : π μ ≠ j := hμ ▸ hij
      simp [γ, Set.indicator, hj]
    · simp [γ, Set.indicator, hμ]
  let S := (Fintype.piFinset fun v => Finset.range (nd v)) ×ˢ (Fintype.piFinset fun v => Finset.range (not_countable_image_ball v))
  let a : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.1 v : ℝ≥0) * δ
  let b : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.2 v : ℝ≥0) * δ
  have com_102 : ∀ (w : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0) v μ, π μ ∈ S →
      (∑ i ∈ S, w v i • γ i) μ = w v (π μ) * μ.toNNReal := by
    intro w v μ hS
    rw [Finset.sum_apply, Finset.sum_eq_single (π μ)]
    · simp [γ, Set.indicator]
    · intro i _ hi
      simp [γ, Set.indicator, Ne.symm hi]
    · exact fun h => absurd hS h
  refine ⟨fun v => ∑ i ∈ S, a v i • γ i, fun v => ∑ i ∈ S, b v i • γ i, fun v => measurable_bounded_weighted_sum γ hγ (a v) S,
    fun v => measurable_bounded_weighted_sum γ hγ (b v) S, ?_, indicator_coordinate_data B N s hy γ (fun i => π ⁻¹' {i}) (fun i => rfl) hγ hdisj a b S⟩
  intro v μ hμ
  have hS : π μ ∈ S := by
    simp only [S, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun v => (hd' v μ hμ).1, fun v => (hc' v μ hμ).1⟩
  have hμ0 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ (by linarith [hμ.1])
  beta_reduce
  rw [com_102 a v μ hS, com_102 b v μ hS]
  simp only [a, b, π, NNReal.coe_mul, NNReal.coe_natCast, hμ0]
  exact ⟨by rw [abs_sub_comm]; exact (hd' v μ hμ).2, by rw [abs_sub_comm]; exact (hc' v μ hμ).2⟩

end com_125.Cone.ContinuousPrimeMeasures
