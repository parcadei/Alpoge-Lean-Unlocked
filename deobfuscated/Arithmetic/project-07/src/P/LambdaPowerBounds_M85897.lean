module
public import P.WeightedScalarBound_M27192
public import P.RankPreservingEvaluationBound_M62856
public import P.AffineRelationSystem_M06503
public import P.ExistsPositiveScaleInteger_M92700
public import P.LambdaPowerBounds_M75852

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
section
variable {K : Type} [Field K] [Infinite K] {W : NormalizedMeasureAction K} {ι Δ : Type} [Fintype ι]
end
theorem _root_.w_arith.ResidueBasisLifts.lambda_power_bounds : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, 0 < s.inu_100 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.inu_100 16 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_le_scale_parameter 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 4 21 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s hl blo_104
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.inu_100; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.inu_100 16 := by rw [Sc.inu_100, inv_pow]; field_simp; ring
theorem _root_.w_arith.ResidueBasisLifts.finite_observable_approximation : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ {K : Type} [Field K] [Infinite K] (W : NormalizedMeasureAction K) [W.IsDense]
    (L : RankPreservingEvaluation W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : characteristic_locus → Δ)
    (z : ι → W.M.F) (h_loc_13854 : Mri_100 L.S), IntegralZeroSetBounds ν s.J⁻¹ → (∀ i, bou_100 Z (z i) ∧ filtration_level_condition (z i) (s.lam ^ 5) ∧ isi_100 (z i) ≤ m) →
    L.weighted_filtration_condition ν (s.inu_100 16) z h_loc_13854 → filtration_level_condition h_loc_13854 (s.lam ^ 5) →
    finite_lattice_configuration L ν (s.inu_100 16) (s.lam ^ 5) (s.inu_100 17) (20 * √(m + 1)) Z z (L.eval_bind_1 0 h_loc_13854) := by
  filter_upwards [w_arith.ResidueBasisLifts.split 16 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.lambda_power_bounds,
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s hs ⟨theta_pos_1, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z h_loc_13854 hν hz h₀ r₀
    Γ _ E x definable_exists_of_reindexing x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg mab_100 uniformized_family_estimate hg
  have hm : 0 ≤ m := (matrix_norm_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, filtration_level_condition (definable_exists_of_reindexing i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exists_integral_derivation_witness hν theta_pos_1 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x definable_exists_of_reindexing z x₀ 0 χ h_loc_13854 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg mab_100 uniformized_family_estimate h₀ r₀ h r
  have close' : dist (L.eval_bind_1 0 ξ) (x₀ ⊞₂ L.eval_bind_1 0 h_loc_13854) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := weighted_filtration_comparison L theta_pos_1.le g h h hg ⟨_, _, hν, theta_pos_1, by positivity, hπ, range⟩ 0
  linarith [displacement_le_add_twice_dist g (x₀ ⊞₂ L.eval_bind_1 0 h_loc_13854) (L.eval_bind_1 0 ξ), dist_comm (L.eval_bind_1 0 ξ) (x₀ ⊞₂ L.eval_bind_1 0 h_loc_13854)]
end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
