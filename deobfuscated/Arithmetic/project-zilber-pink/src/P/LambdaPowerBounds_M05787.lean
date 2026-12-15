module

public import P.WeightedScalarBound_M08425
public import P.RankPreservingEvaluationBound_M62856

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

theorem displacement_le_add_twice_dist {X : Type} [MetricSpace X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X] (g : residue_coordinate_space)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : NormalizedMeasureAction K} {ι Δ : Type} [Fintype ι]

def finite_lattice_configuration (L : RankPreservingEvaluation W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : characteristic_locus → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : characteristic_locus → Γ) (x definable_exists_of_reindexing : ι → W.M.F) (x₀ : W.M.F) (χ : Mri_100 L.S) (g : residue_coordinate_space)
    (δ : ℝ), siegel_uniformization_1 E → Indep E Z →
    (∀ i, mem_polar_cone_1 (x i) ∧ bou_100 E (x i) ∧ filtration_level_condition (definable_exists_of_reindexing i) R ∧ dist (definable_exists_of_reindexing i) (x i) ≤ τ) → mem_polar_cone_1 x₀ →
    bou_100 E x₀ → filtration_level_condition χ R → L.filtration_mass χ ≠ ∞ → ϑ * (L.filtration_mass χ).toReal ≤ 1 →
    (∀ i, dist (L.eval_bind_1 (ν i) χ) (x i) ≤ 3) → dist (L.eval_bind_1 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (definable_exists_of_reindexing i ⊞₂ z i)) (definable_exists_of_reindexing i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem lambda_power_bounds :
    ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 0 < s.inu_100 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.inu_100 16 := by
  filter_upwards [eventually_le_scale_parameter 1, eventually_mul_pow_le_scale 4 21] with s hl blo_104
  refine ⟨by unfold Sc.inu_100; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.inu_100 16 := by rw [Sc.inu_100, inv_pow]; field_simp; ring

theorem finite_observable_approximation : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {K : Type} [Field K] [Infinite K] (W : NormalizedMeasureAction K)
    [W.IsDense] (L : RankPreservingEvaluation W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : characteristic_locus → Δ) (z : ι → W.M.F) (h_loc_13854 : Mri_100 L.S), IntegralZeroSetBounds ν s.J⁻¹ →
    (∀ i, bou_100 Z (z i) ∧ filtration_level_condition (z i) (s.lam ^ 5) ∧ isi_100 (z i) ≤ m) →
    L.weighted_filtration_condition ν (s.inu_100 16) z h_loc_13854 → filtration_level_condition h_loc_13854 (s.lam ^ 5) →
    finite_lattice_configuration L ν (s.inu_100 16) (s.lam ^ 5) (s.inu_100 17) (20 * √(m + 1)) Z z (L.eval_bind_1 0 h_loc_13854) := by
  filter_upwards [_root_.Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.split 16, lambda_power_bounds, eventually_le_scale_parameter 1] with s sp ⟨pos, hlo_200, uniform_index_bound⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z h_loc_13854 hν hz h₀ r₀
  intro Γ _ E x definable_exists_of_reindexing x₀ χ g δ hE hi hx n₀ f₀ hχ fin h_arg_14225 mab_100 uniformized_family_estimate hg
  have hm : 0 ≤ m := (matrix_norm_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have scaled_pair_sum : ∀ i, filtration_level_condition (definable_exists_of_reindexing i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, h_arg_6289⟩ := L.exists_integral_derivation_witness hν pos (by positivity) uniform_index_bound _ scaled_pair_sum
  have sq := sp W L ν (s.inu_100 16) (s.lam ^ 5) m E Z x definable_exists_of_reindexing z x₀ 0 χ h_loc_13854 ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin h_arg_14225 mab_100 uniformized_family_estimate h₀ r₀ hξ h_arg_6289
  have singleton_le_lift_box := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := weighted_filtration_comparison L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, uniform_index_bound, scaled_pair_sum⟩ 0
  linarith [displacement_le_add_twice_dist g (x₀ ⊞₂ L.eval_bind_1 0 h_loc_13854) (L.eval_bind_1 0 ξ), dist_comm (L.eval_bind_1 0 ξ) (x₀ ⊞₂ L.eval_bind_1 0 h_loc_13854)]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
