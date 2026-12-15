module

public import P.SqrtLePrimeMeasureBound_M37473
import P.LeMulOfReciprocalBound_M72481

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

variable {K : Type} [Field K] [Infinite K] {W : NormalizedMeasureAction K}

theorem weighted_filtration_comparison (L : RankPreservingEvaluation W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ)
    (g : residue_coordinate_space) {z z' : ι → W.M.F} {ξ coordinate_values : Mri_100 L.S} (h : L.weighted_filtration_condition ν ϑ z ξ) (h' : L.weighted_filtration_condition ν ϑ z' coordinate_values) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, IntegralZeroSetBounds ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, filtration_level_condition (z i) R) (c : K) :
    dist (g • L.eval_bind_1 c ξ) (L.eval_bind_1 c coordinate_values) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := WeightFiltrationSplitting.base_preserving_action_on_lattice L g
  obtain ⟨ζ, hζ, -⟩ := L.exists_integral_derivation_witness hν pos hR hπ (fun i => g • z i) fun i => (filtration_conditions_smul (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ theta_pos_1 h hζ]
  exact (L.eval_bind_dist_le c ζ coordinate_values).trans ((hζ.exists_eval_growth_lipschitz h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem weighted_scalar_bound (L : RankPreservingEvaluation W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (theta_pos_1 : 0 ≤ ϑ)
    {Z : characteristic_locus → Γ} {z : ι → W.M.F} (hz : ∀ i, bou_100 Z (z i)) {ξ : Mri_100 L.S} (h : L.weighted_filtration_condition ν ϑ z ξ) (c : K) :
    bou_100 Z (L.eval_bind_1 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := WeightFiltrationSplitting.base_preserving_action_on_lattice L g
  rw [← ev, ← push ν ϑ z ξ ξ theta_pos_1 h (by simpa only [hz _ g hg] using h)]

private theorem exists_positive_scale_integer (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.inu_100 (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.inu_100 (c + 1) ^ 2 := by
  filter_upwards [eventually_le_scale_parameter 20, eventually_le_scale 1, eventually_mul_pow_le_scale 64 (14 * c + 6)] with s hl hJ₁ blo_104
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.inu_100, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.inu_100 (c + 1) ^ 2 := by rw [Sc.inu_100, inv_pow]; field_simp; ring

theorem split (c : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {K : Type} [Field K] [Infinite K] (W : NormalizedMeasureAction K) [W.IsDense]
    (L : RankPreservingEvaluation W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : characteristic_locus → Γ) (Z : characteristic_locus → Δ) (x definable_exists_of_reindexing z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ h_loc_13854 ξ : Mri_100 L.S),
    IntegralZeroSetBounds ν s.J⁻¹ → s.inu_100 c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → siegel_uniformization_1 E → Indep E Z →
    (∀ i, mem_polar_cone_1 (x i) ∧ bou_100 E (x i) ∧ filtration_level_condition (definable_exists_of_reindexing i) R ∧ dist (definable_exists_of_reindexing i) (x i) ≤ s.inu_100 (c + 1)) → mem_polar_cone_1 x₀ → bou_100 E x₀ →
    (∀ i, bou_100 Z (z i) ∧ filtration_level_condition (z i) R ∧ isi_100 (z i) ≤ m) →
    filtration_level_condition χ R → L.filtration_mass χ ≠ ∞ → ϑ * (L.filtration_mass χ).toReal ≤ 1 →
    (∀ i, dist (L.eval_bind_1 (ν i) χ) (x i) ≤ 3) → dist (L.eval_bind_1 c₀ χ) x₀ ≤ 3 →
    L.weighted_filtration_condition ν ϑ z h_loc_13854 → filtration_level_condition h_loc_13854 R → L.weighted_filtration_condition ν ϑ (fun i => definable_exists_of_reindexing i ⊞₂ z i) ξ → filtration_level_condition ξ (2 * R) →
    dist (L.eval_bind_1 c₀ ξ) (x₀ ⊞₂ L.eval_bind_1 c₀ h_loc_13854) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [exists_positive_scale_integer c] with s ⟨hl, blo_104, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x definable_exists_of_reindexing z x₀ c₀ χ h_loc_13854 ξ
    hν theta_pos_1 hR _ hE hi hx n₀ f₀ hz hχ fin h_arg_14225 mab_100 uniformized_family_estimate h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have h_le_7333 : 0 ≤ ϑ := le_trans (by unfold Sc.inu_100; positivity) theta_pos_1
  have h_le_1321 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right theta_pos_1 (by positivity))
    rw [Sc.inu_100, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.inu_100 (c + 1) ≤ 1 / 20 := by
    rw [Sc.inu_100, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact WeightFiltrationSplitting.finite_measure_parameter_bound hν (by positivity) (one_le_pow₀ (by linarith)) h_le_1321 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin h_arg_14225
    mab_100 uniformized_family_estimate h₀ r₀ (weighted_scalar_bound L h_le_7333 (fun i => (hz i).1) h₀) h r

end Ari_102.PrimeLocalAnalysis
