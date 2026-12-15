module

public import P.LocalExponentSumSubCorrection_M52190
public import P.FiniteBallConditionOfLe_M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem ultrascale_profile_estimate (hH : galois_field_measure_condition) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), AdmissibleScale cF sc g sc.T →
      (g.β * sc.T) ^ cF ≤ sc.G → sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n b → g.is_ball_bound b → (∀ m μ, b m μ ≤ 1) →
        sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q → Real.log q ≤ sc.T → Nonempty (w.InvariantPairApproximation sc q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w sc g hW hG he h_mem_1684 b q _ hb h_mem_1067 hle height_bound_scaled_monomial h_loc_3603
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  obtain ⟨-, h_loc_12435, h_le_8613, hlo, -, -, -, -⟩ := id hW
  have h_le_1699 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_le_8613
  have h_mem_2083 : 1 < g.β * sc.T := by nlinarith
  have h_loc_7584 : 0 < g.β * sc.T := by linarith
  have h_loc_20596 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
  have matrix_tuple_value : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_2001 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699.le) _
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.exists_computable_growth_exponent P hP).2
  have hW' : AdmissibleScale cH sc g sc.T := AdmissibleScale.finite_ball_condition_of_le hW pol_110 (by omega)
  have h_le_1486 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_loc_20596 (pow_nonneg hY _)).trans height_bound_scaled_monomial
  have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp tan_101).1 h_loc_3603
  obtain ⟨J⟩ := hS w sc g hW' b q hb h_mem_1067 hle h_le_1486 hq'
  have hR : sc.T ^ cH ≤ sc.G := matrix_tuple_value.trans (h_le_2001.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_1699.le (by omega)) matrix_tuple_value (by positivity) (by positivity)
  have lie_bracket_eq_zero_of_ne : (sc.T ^ a)⁻¹ ≤ sc.e := he.ge
  have hτ : sc.τ ≤ (sc.T ^ (4 * a + 4))⁻¹ := by
    have h1 := sc.tau_eq_1
    rw [he] at h1
    have h2 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      congr 2
      ring
    rwa [h2] at h1
  obtain ⟨J', -⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w J hR hB lie_bracket_eq_zero_of_ne hτ lie_bracket_eq_zero_of_ne
  refine ⟨{ toEquivariantApproximation := J', concatenate_intervals := hb, le_one := hle, supp := ?_, hat := ?_, measure_eq_1 := h_loc_3603 }⟩
  · intro m μ hμ
    obtain ⟨i, hi, h_loc_12518⟩ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i := by
      by_contra eva_108
      push_neg at eva_108
      exact hμ (h_mem_1067.2 m μ eva_108)
    obtain ⟨h_arg_5238, h_ne_zero_748⟩ := h_loc_12518
    have hη := g.inv_sq_pos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_ne_zero_748
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans h_loc_12435
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ h_mem_2083 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
    have h_ne_zero_1056 : 0 < g.β := by linarith
    have hlo_156 : 10 * g.β ≤ (g.β * sc.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      have h_loc_10516 : (10 : ℝ) ≤ sc.T * sc.T := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (sc.T * sc.T) := mul_le_mul_of_nonneg_left h_loc_10516 h_ne_zero_1056.le
        _ ≤ (g.β * g.β) * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_ne_zero_1056.le h_le_1699.le) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc.T) ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul h_mem_1684 height_bound_scaled_monomial (by positivity) sc.tau_pos.le

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3
