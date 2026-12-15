module
public import P.AdjointInvariantProjector_M93831
public import P.FiniteMeasureScaleBounds_M81327
import P.DistResidueMapLe_M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.UniformMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

theorem sum_log_bounds_le {T β z : ℝ} (hT : 100 ≤ T) (hβ : T ^ 35 ≤ β) (hz : 0 < z) (h_loc_16434 : z ≤ T) :
    2 * 10 ^ 8 * (4 * T ^ 2) ^ 5 * Real.log ((β * T) ^ 2) ≤ β / z := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_le_2376 : T ≤ T ^ 35 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 35 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_22088 : T ≤ β := h_le_2376.trans hβ
  have h_ne_zero_1056 : 0 < β := by linarith
  set s := Real.sqrt β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr h_ne_zero_1056
  have hss : s ^ 2 = β := Real.sq_sqrt h_ne_zero_1056.le
  have h_le_2928 : Real.log β = 2 * Real.log s := by
    rw [← hss, Real.log_pow]; push_cast; ring
  have h_loc_23497 : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have h_le_8835 : Real.log (β * T) ≤ 2 * Real.log β := by
    have h1 : Real.log (β * T) ≤ Real.log (β * β) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_loc_22088 h_ne_zero_1056.le)
    rw [Real.log_mul h_ne_zero_1056.ne' h_ne_zero_1056.ne'] at h1
    linarith
  have exh_100 : Real.log ((β * T) ^ 2) ≤ 8 * s := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h_loc_16319 : (10 : ℝ) ^ 26 ≤ T ^ 13 := by
    calc (10 : ℝ) ^ 26 = 100 ^ 13 := by norm_num
      _ ≤ T ^ 13 := pow_le_pow_left₀ (by norm_num) hT 13
  have hK : 16384 * 10 ^ 8 * T ^ 11 ≤ s := by
    have h2 : (16384 * 10 ^ 8 * T ^ 11) ^ 2 ≤ β := by
      have e : (16384 * 10 ^ 8 * T ^ 11 : ℝ) ^ 2 = 16384 ^ 2 * 10 ^ 16 * T ^ 22 := by ring
      have e2 : T ^ 35 = T ^ 13 * T ^ 22 := by ring
      have h_le_3140 : 0 ≤ T ^ 22 := by positivity
      rw [e]
      nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  rw [le_div_iff₀ hz]
  have finite_prime_condition_of_max_valuation_diff : (4 * T ^ 2) ^ 5 = 1024 * T ^ 10 := by ring
  rw [finite_prime_condition_of_max_valuation_diff]
  have h_ne_zero_1243 : 0 ≤ T ^ 10 := by positivity
  calc 2 * 10 ^ 8 * (1024 * T ^ 10) * Real.log ((β * T) ^ 2) * z
      ≤ 2 * 10 ^ 8 * (1024 * T ^ 10) * (8 * s) * T := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left exh_100 (by positivity)) h_loc_16434 hz.le (by positivity)
    _ = (16384 * 10 ^ 8 * T ^ 11) * s := by ring
    _ ≤ s * s := mul_le_mul_of_nonneg_right hK hs0.le
    _ = β := by rw [← hss]; ring

theorem siegel_weighted_fiber_estimate : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ),
    AdjointInvariantProjector c sc g S z → ∀ (M : ℝ), 1 ≤ M → ∀ {Γ : Type} [Fintype Γ] (Z : characteristic_locus → Γ), siegel_uniformization_1 Z →
    ∀ (x : w.A.M.F) (R D o : ℝ), w.WeightedFiberEstimate x R D o → R ≤ 4 * sc.T ^ 2 → D ≤ 2 * g.β * sc.T →
      w.WeightedFiberEstimate (filtration_level_condition_bounded_filtration_map Z x) (R + 1 / (2 * sc.T)) (D + M * g.β / z) (o + 1 / sc.T) := by
  refine ⟨280, fun c hc w sc g S z hm M hM Γ _ Z int_109 x R D o hx hR hD => ?_⟩
  obtain ⟨⟨-, -⟩, -, -, h_loc_22088, -, hΛ, -⟩ := hm.log_terms_le_fractional_powers
  have hT := sc.hundred_le_thirtieth_power
  have hz := hm.one_le_z
  have h_mem_158 := hm.valuation_bound_of_transcendental_ratio
  have hSc := hm.pow_le_scale_1
  have h_ne_zero_1056 := g.beta_condition
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_16402 : (10 : ℝ) ^ 10 ≤ sc.T := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ S ^ c := pow_le_pow_left₀ (by norm_num) (by linarith) c
      _ ≤ sc.T := hSc
  have h_le_8621 : sc.T ^ 35 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_22088
  have h_loc_7889 : sc.T ^ 15 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_22088
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_7889
  have h_mem_2083 : 2 ≤ g.β * sc.T := by nlinarith
  have hr : ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1.FiniteMeasureScaleBounds ((g.β * sc.T) ^ 2) (4 * sc.T ^ 2) 1 := by
    refine ⟨by nlinarith, ?_, ?_, le_refl _, ⟨sc.ω, ?_⟩⟩
    · have h_le_3817 : 0 ≤ sc.T ^ 14 := by positivity
      have hb : 65536 * sc.T ^ 14 ≤ g.β   := by
        calc 65536 * sc.T ^ 14 ≤ sc.T     * sc.T ^ 14 := by
              apply mul_le_mul_of_nonneg_right _ h_le_3817; linarith
          _ = sc.T ^ 15 := by ring
          _ ≤ g.β := h_loc_7889
      have e1 : (4 * sc.T ^ 2) ^ 8 = (65536 * sc.T ^ 14) * sc.T ^ 2 := by ring
      have e2 : (g.β * sc.T) ^ 2 = (g.β   * g.β) * sc.T ^ 2 := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right    _ (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]
      nlinarith
    · rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hΛ
  have hη : 1 / (8 * (4 * sc.T ^ 2)) ≤ 1 / (2 * sc.T) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_le_3447 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hP := ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1.local_weighted_fiber_estimate_1 hr hx hR (by nlinarith) int_109.1 hη h_le_3447
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hSc
  have h_loc_17294 := sum_log_bounds_le hT h_le_8621 (by linarith) (by linarith : z ≤ sc.T)
  have h_loc_5860 : g.β / z ≤ M * g.β / z := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith
  have spe_100 : 2 * (1 / (2 * sc.T)) = 1 / sc.T := by
    field_simp
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono _ hP le_rfl (by linarith) (by linarith)

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.UniformMeasure
