module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.LocalExponentSumSubCorrection_M52190
public import P.ValuationMatrixNormLeSqrt_M12812
public import P.BilinearFormLowerBound_M15707
public import P.IntegralTestSmul_M69891
public import P.IndicatorMeasureEqBallProfile_M00035
public import P.DistinctCoordinateModuliAux_M62055

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem eventual_galois_field_estimate (hH : galois_field_measure_condition) (hR : galois_number_field_condition_4) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    FiniteMeasureScaleBounds c sc g → 2 * (1 - 3 / sc.T) ≤ Real.exp (g.K * g.η) →
    Real.exp (g.K * g.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : ℕ, sc.n ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ (2 : ℝ) ^ k →
      (2 : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.InvariantPairApproximation sc (2 ^ k)
        (com_125.Cone.pri_103 sc.n fun μ => ∑ i ∈ Finset.range g.K, (g.tendsto_centered_value_log i).indicator 1 μ))
      (B : characteristic_locus → ZMod (2 ^ k)), siegel_uniformization_1 B →
      dist (filtration_level_condition_bounded_filtration_map (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (J.Y B ⊞₂ (sc.T ^ 2).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (B o).val / 2 ^ sc.n))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ C * sc.n / sc.T := by
  obtain ⟨cF, hF⟩ := com_125.filtration_polynomial_data hH hR
  refine ⟨400, max cF 6, ?_⟩
  intro w sc g h_loc_2028 h3 h1 k hk hei_109 height_linear_forms_le J B hB
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_5467 : FiniteMeasureScaleBounds 6 sc g := FiniteMeasureScaleBounds.mono (le_max_right _ _) h_loc_2028
  have h_loc_23243 : FiniteMeasureScaleBounds cF sc g := FiniteMeasureScaleBounds.mono (le_max_left _ _) h_loc_2028
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_le_3914 : sc.e ≤ (sc.T ^ 6)⁻¹ := h_loc_5467.1.1
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  set W := w.A.toNormalizedMeasureAction with hW
  let q₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h_lt_1297 : ((q₀ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  have h_le_8796 : sc.T ^ 6 ≤ g.β := h_loc_5467.2.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := by
    have h_loc_21736 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have h_mem_1528 : 0 ≤ sc.Y := by linarith [sc.seven_le_scale]
  have h_loc_23196 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k := by
    rw [h_lt_1297]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083
      (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_mem_1528 _)) hei_109
  have h_loc_13532 := FiniteMeasureEstimates.concatenate_grid_intervals g sc.n
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = ((FiniteMeasureEstimates.ball_tower_constants g sc.n).trunc (FiniteMeasureEstimates.ball_tower_constants g sc.n).n).concatenate_intervals →
      ∀ J' : w.InvariantPairApproximation sc ((q₀ : ℕ) ^ k) a,
        matrix_family_bilinear_form (J'.Y B) (witt_lift_matrix_condition W fun o => (B o).val / (q₀ : ℕ) ^ sc.n) ≤ 1 / sc.T := by
    intro a ha J'
    subst ha
    exact hF w sc g h_loc_23243 q₀ (by rw [h_lt_1297]; linarith) g.K (FiniteMeasureEstimates.ball_tower_constants g sc.n)
      (FiniteMeasureEstimates.truncation_length_le g sc.n) (by rw [h_lt_1297]; exact h1) k sc.n (FiniteMeasureEstimates.truncation_length_le g sc.n) hk
      h_loc_23196 (by rw [h_lt_1297]; exact height_linear_forms_le) J' B hB
  have h_loc_8795 : matrix_family_bilinear_form (J.Y B) (witt_lift_matrix_condition W fun o => (B o).val / 2 ^ sc.n) ≤ 1 / sc.T :=
    key (FiniteMeasureEstimates.ball_profile g sc.n) h_loc_13532.symm J
  have hu := DyadicResidues.distinct_coordinate_moduli_aux hk hB
  have h_loc_24806 := DyadicResidues.residual_additivity_exception W hk B
  have hF0 := com_125.valuation_condition_div_prime_pow W hk B
  have hρ : 0 < (sc.T ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have h_loc_17783 := FiniteDistribution_1.valuation_matrix_norm_sq_expansion (W := W) hu (J.Y B) hρ
  rw [h_loc_24806, Real.coe_toNNReal _ (by positivity)] at h_loc_17783
  rw [hF0]
  refine h_loc_17783.trans ?_
  rw [← hF0]
  have hA := (uniform_pair_iff.1 hu).1
  have h_loc_7096 : isi_100 (witt_lift_matrix_condition W fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 = sc.n * Real.log 2 := by
    rw [local_value_sq_eq hA.1, hA.H, ZMod.card, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hg2 := FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J hB
  have hip := FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_integral_error w J hB
  have e1 := FiniteMeasureEstimates.interval_self_comparison g sc.n
  have e2 := FiniteMeasureEstimates.interval_weight_integral g sc.n
  erw [e1] at hg2
  erw [e2] at hip
  set M := (g.K : ℝ) * g.η with hM
  have first_period_eq : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le
  have h_le_4603 : M ≤ Real.log 2 := by
    have h2 : Real.exp M ≤ 2 := le_trans h1 (by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith)
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) h2
  have h_le_995 : Real.log 2 - 6 / sc.T ≤ M := by
    have hx0 : 0 < 1 - 3 / sc.T := by
      have : 3 / sc.T ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_loc_22210
      linarith
    have hl := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_mul (by norm_num) hx0.ne'] at hl
    have hb := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (1 - 3 / sc.T)⁻¹ = sc.T / (sc.T - 3) := by
      field_simp
    have hq : sc.T / (sc.T - 3) - 1 ≤ 6 / sc.T := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) adj_101]
      nlinarith
    rw [hinv] at hb
    linarith
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set u := 1 / sc.T with hu'
  have hu0 : 0 ≤ u := by positivity
  have hE : sc.e * sc.T ≤ u := by
    have matrix_submodule_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
    have abv_100 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_le_3914 (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [hu', le_div_iff₀ adj_101]
    nlinarith
  have h_loc_6260 : u ≤ sc.n * u := le_mul_of_one_le_left hu0 hn1
  have val_151 : (sc.n : ℝ) * (Real.log 2 - M) ≤ sc.n * (6 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_loc_10154 : 6 / sc.T = 6 * u := by rw [hu']; ring
    linarith [h_le_995, h_loc_10154]
  set g2 := isi_100 (J.Y B) ^ 2 with h_arg_12255
  have h_le_850 : g2 ≤ sc.n * M + 100 * (sc.e * sc.T) := by linarith [(abs_le.1 hg2).2]
  have h_loc_12072 : sc.n * M - 100 * (sc.e * sc.T) ≤ matrix_family_bilinear_form (J.Y B) (witt_lift_matrix_condition W B) := by linarith [(abs_le.1 hip).1]
  have h_le_3357 : 0 ≤ g2 := by positivity
  have h_le_1691 : g2 ≤ sc.n + 1 := by
    have : (sc.n : ℝ) * M ≤ sc.n := mul_le_of_le_one_right (by positivity) (h_le_4603.trans h_loc_5194)
    have : 100 * (sc.e * sc.T) ≤ 1 := by
      have : u ≤ 1 / 100 := by rw [hu']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_loc_22210
      linarith
    linarith
  have height_ratio_le : g2 / sc.T ^ 2 ≤ sc.n * u + u := by
    rw [show (sc.n : ℝ) * u + u = (sc.n + 1) / sc.T by rw [hu']; ring, div_le_div_iff₀ (by positivity) adj_101]
    have h_loc_10516 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc g2 * sc.T ≤ (sc.n + 1) * sc.T := mul_le_mul_of_nonneg_right h_le_1691 adj_101.le
      _ ≤ (sc.n + 1) * sc.T ^ 2 := mul_le_mul_of_nonneg_left h_loc_10516 (by positivity)
  rw [h_loc_7096]
  have hgoal : ((400 : ℕ) : ℝ) * sc.n / sc.T = 400 * (sc.n * u) := by rw [hu']; push_cast; ring
  rw [hgoal]
  linarith [h_loc_8795, height_ratio_le, h_le_850, h_loc_12072, val_151, hE, h_loc_6260]

end ExtendedRiemannHypothesis_1.Filter
