module
public import P.UltrafilterGaloisBounds_M67883
public import P.ExistsRefinedRationalUltrascale_M17813

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_secondary_ultrascale (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    w.ball_scale_condition c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : RationalUltrascale, ultrascale_ball_condition_1 w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := exists_refined_rational_ultrascale L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, h_mem_1684, h_loc_13545, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have h_le_6995 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_thirtieth_power]
  have h_lt_905 : 0 < sc'.T := by linarith
  have ten_101 : ∀ {a b : ℕ}, a ≤ b → sc'.T ^ a ≤ sc'.T ^ b := fun h => pow_le_pow_right₀ h_le_6995 h
  have hinv : ∀ {a b : ℕ}, a ≤ b → (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    fun h => inv_anti₀ (by positivity) (ten_101 h)
  have h_ne_zero_454 : 0 ≤ sc'.G := by linarith [sc'.cubic_splitting_bound]
  have h_loc_16956 : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, abv_100, h7, h_loc_9582⟩, h_loc_22099, extension_size_le⟩ :=
    FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w hR'.2 h_le_6995 (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, h_loc_12435, -⟩⟩ := hR.1
  let sc₂ : RationalUltrascale :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      ramification_index_pos := by positivity
      linear_count_le_log_cube := by
        rw [one_div]
        simpa using hinv (a := 1) (b := c₂) hc₂
      tau_eq_1 := by
        calc sc'.τ ≤ (sc'.T ^ (4 * c₂ + 54 + cF))⁻¹ := h_loc_13545
          _ ≤ (sc'.T ^ ((c₂ + 1) * 4))⁻¹ := hinv (by omega)
          _ = ((sc'.T ^ c₂)⁻¹ / sc'.T) ^ 4 := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      bound_trans_eq := by
        refine le_trans ?_ sc'.bound_trans_eq
        refine pow_le_pow_left₀ (div_nonneg h_ne_zero_454 (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left h_ne_zero_454 sc'.ramification_index_pos (he ▸ hinv (by omega)) }
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hle_124 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_3903 : Real.log sc.T ≤ sc.T := (Real.log_le_sub_one_of_pos h_loc_18580).trans (by linarith)
  have h_lt_154 := g.inv_sq_pos
  have h_le_7144 := g.scale_eq_4
  have h_le_1717 : g.η⁻¹ ≤ sc.T := (inv_le_comm₀ h_loc_18580 h_lt_154).1 hη
  have hm1 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) < Real.log sc.T / g.η + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hle_124 h_lt_154.le)
  have height_ratio_le : Real.log sc.T / g.η ≤ sc.T * sc.T := by
    rw [div_eq_mul_inv]
    exact mul_le_mul h_loc_3903 h_le_1717 (inv_nonneg.2 h_lt_154.le) h_loc_18580.le
  have h_loc_10744 : ((finite_ball_data_1 g sc.T).K : ℝ) = (g.K : ℝ) + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by
    simp [finite_ball_data_1]
  have h_le_8576 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_14574 : ((finite_ball_data_1 g sc.T).K : ℝ) ≤ sc'.T := by
    rw [h_loc_10744, hT]
    have : sc.T + sc.T * sc.T + 1 ≤ sc.T ^ 3 := by nlinarith
    linarith
  have h_le_5082 : Real.exp ((finite_ball_data_1 g sc.T).K * (finite_ball_data_1 g sc.T).η) ≤ sc'.T := by
    have complex_coordinates : (finite_ball_data_1 g sc.T).η = g.η := rfl
    rw [h_loc_10744, complex_coordinates, hT, add_mul, Real.exp_add]
    have h_loc_5414 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η ≤ Real.log sc.T + g.η := by
      have := mul_le_mul_of_nonneg_right hm1.le h_lt_154.le
      rwa [add_mul, div_mul_cancel₀ _ h_lt_154.ne', one_mul] at this
    have hE : Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ 3 * sc.T := by
      calc Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ Real.exp (Real.log sc.T + g.η) :=
            Real.exp_le_exp.2 h_loc_5414
        _ = sc.T * Real.exp g.η := by rw [Real.exp_add, Real.exp_log h_loc_18580]
        _ ≤ sc.T * 3 := by
            gcongr
            calc Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
              _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ = 3 * sc.T := by ring
    calc Real.exp (g.K * g.η) * Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ sc.T * (3 * sc.T) :=
          mul_le_mul h_loc_12435 hE (Real.exp_pos _).le h_loc_18580.le
      _ ≤ sc.T ^ 3 := by nlinarith
      _ ≤ sc.T ^ 30 := h_le_8576
  have h_loc_16231 : AdmissibleScale c₂ sc₂ (finite_ball_data_1 g sc.T) sc₂.T := ⟨h_loc_14574, h_le_5082, h3, h4, h5, abv_100, h7, h_loc_9582⟩
  have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ h_le_6995).trans h_loc_16956
  have h_mem_2083 : 1 ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_1699 h_le_6995
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, h_mem_1684, h_loc_13545.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (ten_101 (by omega)) hne_106).trans hG,
    (pow_le_pow_right₀ h_mem_2083 (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, h_mem_1684⟩, h_loc_16231⟩, h_loc_16231, h_loc_22099, extension_size_le⟩

end com_125.Field.Quantitative_1.subspace_bound_condition
