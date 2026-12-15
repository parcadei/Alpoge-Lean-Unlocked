module
public import P.ExistsUniformWeightPowerBound_M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlockMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem valuation_derivation_change_le {T e : ℝ} {c c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ c)⁻¹)
    (hc : c₁ + 2 ≤ c) : 100 * e * T ≤ (T ^ c₁)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hc' : T ^ c₁ * T ^ 2 ≤ T ^ c := by
    rw [← pow_add]
    exact pow_le_pow_right₀ pol_110 (by omega)
  have hpc : 0 < T ^ c := by positivity
  have hpc₁ : 0 < T ^ c₁ := by positivity
  have h1 : 100 * e * T ≤ T ^ 2 * (T ^ c)⁻¹ := by
    have h_loc_18083 : 100 * T ≤ T ^ 2 := by nlinarith
    have hinv : 0 ≤ (T ^ c)⁻¹ := by positivity
    calc 100 * e * T = (100 * T) * e := by ring
      _ ≤ T ^ 2 * (T ^ c)⁻¹ := mul_le_mul h_loc_18083 he he0 (by positivity)
  have h2 : T ^ 2 * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpc, ← div_eq_inv_mul, le_div_iff₀ hpc₁]
    linarith
  linarith

theorem uniformization_local_test_bound (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) (X : characteristic_locus → ZMod q), siegel_uniformization_1 X →
      isi_100 (J.Y X) ^ 2 ≤ profile_comparison sc.n a a + (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 2, fun c hc w sc g hR q _ a J X hX => ?_⟩
  have h := J.abs_sq_sub_profile_le w hX
  have hlo_102 := valuation_derivation_change_le sc.hundred_le_thirtieth_power sc.ramification_index_pos.le hR.1.1 hc
  have h' := (abs_le.mp h).2
  linarith

end ExtendedRiemannHypothesis_1.ModularBlockMeasures
