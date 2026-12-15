module
public import P.LocalExponentSumSubCorrection_M52190
public import P.PreservedUnderNonnegShift_M89056

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem AdmissibleScale.finite_ball_condition_of_le {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {T' : ℝ} (hW : AdmissibleScale c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : AdmissibleScale c' sc g T' := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_mem_2083 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ h_mem_2083 hc
  refine ⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, abv_100, fun P hP => ?_, h_loc_9582⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  gcongr

theorem exists_measure_approximation_exponent (h : galois_field_measure_condition) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → AdmissibleScale c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.InvariantPairApproximation sc q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w sc g T' hT h_loc_6344 hW hG hτ h_mem_1684 a q _ ha h_mem_1067 hle height_bound_scaled_monomial hq
  have h_loc_22210 : 100 ≤ T' := sc.hundred_le_thirtieth_power.trans hT
  have pol_110 : 1 ≤ T' := by linarith
  have adj_101 : 0 < T' := by linarith
  obtain ⟨hK, h_loc_12435, h_le_8613, hlo, hΛ, -, -, -⟩ := id hW
  have h_le_1699 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le h_le_8613
  have h_mem_2083 : 1 < g.β * T' := by nlinarith
  have h_loc_7584 : 0 < g.β * T' := by linarith
  have h_loc_20596 : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
  have matrix_tuple_value : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_2001 : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699.le) _
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.exists_computable_growth_exponent P hP).2
  have h_loc_20888 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq.trans hT, hundred_le_thirtieth_power := h_loc_22210,
      cubic_splitting_bound := le_rfl, ramification_index_pos := inv_pos.2 adj_101, linear_count_le_log_cube := (one_div T').ge, tau_pos := by positivity,
      tau_eq_1 := le_rfl, bound_trans_eq := h_loc_20888 }
  have hW' : AdmissibleScale cH sc' g sc'.T := (AdmissibleScale.finite_ball_condition_of_le hW pol_110 (by omega) : AdmissibleScale cH sc g T')
  have h_le_1486 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_loc_20596 (pow_nonneg hY _)).trans height_bound_scaled_monomial
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := hq.trans (Real.exp_le_exp.2 hT)
  obtain ⟨J⟩ := hH w sc' g hW' a q ha h_mem_1067 hle h_le_1486 hq'
  have hR : T' ^ cH ≤ sc.G := matrix_tuple_value.trans (h_le_2001.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_1699.le (by omega)) (matrix_tuple_value) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  obtain ⟨J', -⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w J hR hB he hτ' he
  refine ⟨{ toEquivariantApproximation := J', concatenate_intervals := ha, le_one := hle, supp := ?_, hat := ?_, measure_eq_1 := ?_ }⟩
  · intro m μ hμ
    obtain ⟨i, hi, h_loc_12518⟩ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i := by
      by_contra eva_108
      push Not at eva_108
      exact hμ (h_mem_1067.2 m μ eva_108)
    obtain ⟨h_arg_5238, h_ne_zero_748⟩ := h_loc_12518
    have hη := g.inv_sq_pos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_ne_zero_748
      _ ≤ g.β * T' := by gcongr; exact e2.trans h_loc_12435
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ h_mem_2083 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
    have h_ne_zero_1056 : 0 < g.β := by linarith
    have hlo_156 : 10 * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      have h_loc_10516 : (10 : ℝ) ≤ T' * T' := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (T' * T') := mul_le_mul_of_nonneg_left h_loc_10516 h_ne_zero_1056.le
        _ ≤ (g.β * g.β) * (T' * T') :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_ne_zero_1056.le h_le_1699.le) (by positivity)
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul h_mem_1684 height_bound_scaled_monomial (by positivity) sc.tau_pos.le
  · have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    exact (Real.log_le_iff_le_exp tan_101).2 hq

end com_125
