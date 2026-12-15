module

public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExponentialRadiusMono_M74540
public import P.ExistsUniformWeightPowerBound_M38826
public import P.NonnegOfInvariantApproximation_M63565
public import P.ValuationMatrixNormLeSqrt_M12812
public import P.TopValEq_M18435
public import P.FiltrationEstimateOfIndep_M12141
public import P.LowerScaleLeHeight_M20510
public import P.MeasureProfileEqIndicator_M92975
public import P.WrapProbabilityLeDivModulus_M90389
public import P.CoprimeUltrascaleEstimate_M41127
public import P.BoundedFiltrationMapAddSmul_M67664
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378

public import P.ExistsPowerBetweenBounds_M30107

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FinitePrimeSelection

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.NonnegativeLogarithm_1

set_option maxHeartbeats 800000 in
theorem exists_prime_interval_exponent (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → nonnegative_function_family_bound m a → (∀ j μ, a j μ ≤ 1) → g.is_ball_bound a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
    ∀ (s Q : ℕ) [NeZero s] [NeZero Q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ Q → q₀ ^ m * s ≤ Q →
      Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.InvariantPairApproximation sc Q a) (B : characteristic_locus → ZMod Q) (X : characteristic_locus → ZMod (q₀ ^ m * s)), siegel_uniformization_1 (exi_114 B X) →
      matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨h_arg_2628, h_loc_8193⟩ := PrimeDistribution_15.exists_prime_window_constant hS
  obtain ⟨pre_100, hI⟩ := UnipotentFactorBounds.exists_refined_ultrascale hS (h_arg_2628 + 3) (2 * c₁ + 10) (by omega) (by omega)
  refine ⟨pre_100 + 4 * (4 * c₁ + 16) + 4, ?_⟩
  intro w sc g hR hG q₀ _ hq₀ h_loc_12004 l L h_loc_18130 h_mem_156 a m hm hst h_le_3549 hon hsupp s Q _ _ one_sub_commutes_ad h_le_313 h_loc_2990 J B X hBX
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, h_mem_1684⟩, hK, h_loc_12435, h_loc_22088, h_le_6179, h_mem_1573, h_arg_13355, h_loc_5707, h_le_5311⟩ := hR
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hRI : FiniteMeasureScaleBounds pre_100 sc g := FiniteMeasureScaleBounds.mono (by omega) ⟨⟨he, h_mem_1684⟩, hK, h_loc_12435, h_loc_22088, h_le_6179, h_mem_1573, h_arg_13355, h_loc_5707, h_le_5311⟩
  have h_mem_1697 : (g.β * sc.T) ^ pre_100 ≤ sc.G := le_trans (pow_le_pow_right₀ h_loc_8098 (by omega)) hG
  obtain ⟨sc', hω, hn, hlo, hY, hT', lie_bracket_eq_zero_of_ne, hee, hG', hτ', hR', h_le_1486, h_le_5024, h_cont_47⟩ := hI w sc g hRI h_mem_1697
  have h_loc_14989 : 2 ≤ q₀ := hq₀.two_le
  have h_le_4740 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := exists_power_between_bounds h_loc_14989 (A := Real.exp (3 * sc.T / 2))
    (Real.one_le_exp (by linarith))
  have h_loc_15738 : sc.T ≤ Real.exp (sc.T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := sc.T / 2) (by linarith)
    nlinarith
  have h_loc_14299 : ((q₀ ^ k : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Nat.cast_pow]
    calc (q₀ : ℝ) ^ k ≤ q₀ * Real.exp (3 * sc.T / 2) := valuation_condition_of_analytic_hypotheses
      _ ≤ Real.exp (sc.T / 2) * Real.exp (3 * sc.T / 2) :=
          mul_le_mul_of_nonneg_right (h_loc_12004.trans h_loc_15738) (Real.exp_pos _).le
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; ring_nf
  have h_lt_1235 : Real.exp (3 * sc.T / 2) ≤ ((q₀ ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact val_151
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_22335 : (Q : ℝ) ≤ Real.exp (sc.T / 2) := by
    rw [← Real.log_le_iff_le_exp h_lt_421]; exact h_loc_2990
  have h_le_6305 : (1 : ℝ) ≤ sc.T ^ (pre_100 + 4 * (4 * c₁ + 16) + 4) := one_le_pow₀ pol_110
  have h_loc_6208 : (q₀ : ℝ) ^ m ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) h_le_6305) one_sub_commutes_ad
  have uniform_intermediate_valuation_condition_1 : m ≤ k := by
    by_contra hcon
    have h1 : (q₀ : ℝ) ^ k ≤ (q₀ : ℝ) ^ m := pow_le_pow_right₀ h_le_4740 (by omega)
    have h2 : Real.exp (sc.T / 2) < Real.exp (3 * sc.T / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ pol_110 (by omega)
  have h_loc_20011 : 2 * sc.T ≤ sc'.T := by
    rw [hT']
    have h1 : sc.T ^ 2 ≤ sc.T ^ (2 * c₁ + 10) := pow_le_pow_right₀ pol_110 (by omega)
    nlinarith
  obtain ⟨J', hJ'⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w J hω hn hlo hY hTT' hee hG'.ge hτ'.le
    (by rw [hY, hn, hτ']; exact J.hat)
  obtain ⟨h_ne_zero_1238, h_loc_20584, hBX⟩ := uniform_pair_iff.1 hBX
  haveI : NeZero (q₀ ^ k) := inferInstance
  obtain ⟨B₂, hB₂, h_arg_10602⟩ := exists_independent_subset_rank_bound (ZMod (q₀ ^ k)) (Z := exi_114 B X) (Loc.exi_114 h_ne_zero_1238.1 h_loc_20584.1)
  have h_loc_480 : siegel_uniformization_1 (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ∧ Indep (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) X := by
    have h := Indep.finite_polynomial_system_estimate h_ne_zero_1238 hBX fun x : ZMod (q₀ ^ m * s) => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h
  have hL : siegel_uniformization_1 (fun o => B₂ o + (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ℕ) : ZMod (q₀ ^ k))) ∧
      Indep (fun o => B₂ o + (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ℕ) : ZMod (q₀ ^ k))) (exi_114 B X) := by
    have h := Indep.finite_polynomial_system_estimate hB₂ h_arg_10602 fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight ((((z.1 + ((z.2.val : ℤ) : ZMod Q)).val : ℕ) : ZMod (q₀ ^ k)))
    exact h
  have h_le_8593 : 0 < q₀ ^ m := pow_pos hq₀.pos m
  have hU : ∀ o, ((((X o).val / q₀ ^ m : ℕ) : ZMod s)).val = (X o).val / q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (X o)))
  have h_le_5730 : ∀ o, ((((X o).val % q₀ ^ m : ℕ) : ZMod (q₀ ^ m))).val = (X o).val % q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.mod_lt _ h_le_8593)
  have hUX : observable_relation (fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) X := fun ω ω' h => by simp only [h]
  have h_loc_17673 : siegel_uniformization_1 (exi_114 B X) := uniform_pair_iff.2 ⟨h_ne_zero_1238, h_loc_20584, hBX⟩
  have hu : siegel_uniformization_1 (exi_114 (exi_114 B X) B₂) := uniform_pair_iff.2 ⟨h_loc_17673, hB₂, h_arg_10602.symm⟩
  have h_le_2327 : 2 * q₀ ^ m ≤ Q := by
    have h1 : (2 : ℝ) ≤ sc.T ^ (pre_100 + 4 * (4 * c₁ + 16) + 4) :=
      le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
    have h3 : (2 : ℝ) * q₀ ^ m ≤ Q :=
      calc (2 : ℝ) * q₀ ^ m ≤ sc.T ^ (pre_100 + 4 * (4 * c₁ + 16) + 4) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (q₀ : ℝ) ^ m * sc.T ^ (pre_100 + 4 * (4 * c₁ + 16) + 4) := mul_comm _ _
        _ ≤ Q := one_sub_commutes_ad
    exact_mod_cast h3
  obtain ⟨M, analytic_differentiability_14, h_loc_23854, hW⟩ := ModularIndices.flat_residue_comparison_of_modulus_bounds w h_le_313 h_le_2327 hu _ hU _ h_le_5730
  obtain ⟨J₂⟩ := h_cont_47 a (q₀ ^ k) J.concatenate_intervals hon h_le_3549 h_lt_1235 h_loc_14299
  have h_le_3664 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc'.T) := by
    refine h_mem_156.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTT'
    linarith
  have h_loc_20043 : (1 : ℝ) ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_1699 (by linarith)
  have h_le_800 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ (h_arg_2628 * (sc'.n + 1)) ≤ (q₀ : ℝ) ^ k := by
    rw [hY, hn]
    have h1 : (g.β * sc'.T) ^ (h_arg_2628 * (sc.n + 1)) ≤ (g.β * sc'.T) ^ ((h_arg_2628 + 3) * (sc.n + 1)) :=
      pow_le_pow_right₀ h_loc_20043 (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (sc.Y ^ sc.n) 0 with h_mem_1528 | h_mem_1528
    · have : sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_arg_2628 * (sc.n + 1)) < 0 :=
        mul_neg_of_neg_of_pos h_mem_1528 (by positivity)
      linarith [pow_pos (show (0 : ℝ) < q₀ by positivity) k]
    calc sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_arg_2628 * (sc.n + 1))
        ≤ sc.Y ^ sc.n * (g.β * sc'.T) ^ ((h_arg_2628 + 3) * (sc.n + 1)) := mul_le_mul_of_nonneg_left h1 h_mem_1528
      _ ≤ Real.exp (3 * sc.T / 2) := h_le_1486
      _ ≤ (q₀ : ℝ) ^ k := val_151
  have h_loc_19041 : (q₀ : ℝ) ^ k ≤ Real.exp sc'.T := by
    have := h_loc_14299; rw [Nat.cast_pow] at this
    exact this.trans (Real.exp_le_exp.2 h_loc_20011)
  obtain ⟨η, witt_lift_condition, h_le_7144, h_arg_1972⟩ := h_loc_8193 w sc' g (FiniteMeasureScaleBounds.mono (by omega) hR') q₀ hq₀ (h_loc_12004.trans hTT') l L h_loc_18130 h_le_3664
    a m (by rw [hn]; exact hm) hst h_le_3549 hon hsupp k uniform_intermediate_valuation_condition_1 h_le_800 h_loc_19041
    (fun η h1 h2 h3 => h_cont_47 η (q₀ ^ k) (hn ▸ h1) h2 h3 h_lt_1235 h_loc_14299)
  have h_ne_157 : (0 : ℝ) < q₀ := by positivity
  have h_loc_24884 : 4 * g.β * (Q : ℝ) ≤ (q₀ : ℝ) ^ k :=
    calc 4 * g.β * (Q : ℝ) ≤ 4 * g.β * Real.exp (sc.T / 2) :=
          mul_le_mul_of_nonneg_left h_loc_22335 (by linarith)
      _ ≤ Real.exp (3 * sc.T / 2) := h_le_5024
      _ ≤ (q₀ : ℝ) ^ k := val_151
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_loc_11977 : 4 * (Q : ℝ) ≤ sc.τ * (q₀ : ℝ) ^ k := by
    calc 4 * (Q : ℝ) = g.β⁻¹ * (4 * g.β * Q) := by field_simp
      _ ≤ g.β⁻¹ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_left h_loc_24884 (inv_nonneg.2 h_ne_zero_1056.le)
      _ ≤ sc.τ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right h_mem_1684 (by positivity)
  have h_loc_8527 : 4 * (q₀ : ℝ) ^ m ≤ sc'.τ * (q₀ : ℝ) ^ k := by
    rw [hτ']; linarith [mul_le_mul_of_nonneg_left h_loc_6208 (show (0 : ℝ) ≤ 4 by norm_num)]
  have hN := ResidueThresholds.digit_scale_weight_estimate w uniform_intermediate_valuation_condition_1 J₂ witt_lift_condition h_le_7144 h_loc_8527 h_arg_1972 analytic_differentiability_14
  have h_loc_2546 := funext h_loc_23854
  rw [← h_loc_2546] at hN
  have h_loc_10029 := hW (J₂.Y _) (J₂.fix _ hL.1)
  have h_loc_6445 := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J₂ hL.1
  set p : ℝ := ((q₀ ^ m : ℕ) : ℝ) / (Q : ℝ) with hp
  have log_height_linear_family : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have he'0 : 0 ≤ sc'.e := sc'.ramification_index_pos.le
  have hlo_132 : 0 ≤ sc'.T := by linarith
  have h_le_126 : 0 ≤ 1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
      2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by positivity
  have h_loc_7251 : matrix_family_bilinear_form (J₂.Y fun o => B₂ o + (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂)) ≤
      1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
        2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by
    have h1 : 2 * isi_100 (J₂.Y fun o => B₂ o + (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ℕ) : ZMod (q₀ ^ k))) *
        Real.sqrt (Real.binEntropy p) ≤ 2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) :=
      mul_le_mul_of_nonneg_right (by linarith) log_height_linear_family
    linarith only [h_loc_10029, hN, h1]
  have h_loc_5089 : observable_relation (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) (exi_114 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  have h_loc_7865 : observable_relation (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) (exi_114 B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [exi_114, h1, h2]
  have h_loc_16870 : observable_relation (exi_114 (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) (exi_114 B X) :=
    fun ω ω' h => by
      have h1 := h_loc_5089 ω ω' h
      have h2 := h_loc_7865 ω ω' h
      simp only [exi_114] at h1 h2 ⊢
      rw [h1, h2]
  have h_loc_15458 : Indep (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) B₂ := Indep.mono h_arg_10602.symm h_loc_5089 (FiniteMeasureModels.random_variable_relation_refl _)
  have hcard : (Fintype.card (ZMod (q₀ ^ k)) : ℝ) ≤ Real.exp sc'.T := by
    rw [ZMod.card]; exact h_loc_14299.trans (Real.exp_le_exp.2 h_loc_20011)
  have h_mem_426 : (Q : ℝ) / ((q₀ ^ k : ℕ) : ℝ) ≤ sc'.τ / 4 := by
    rw [hτ', div_le_div_iff₀ (by rw [Nat.cast_pow]; positivity) (by norm_num), Nat.cast_pow]
    linarith only [h_loc_11977]
  have hO := ResidueMeasure_8.wrap_probability_le_div_modulus hB₂ (V := fun o => (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val) (Q := Q) (fun o => ZMod.val_lt _)
  have hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => B₂ o + (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ℕ) : ZMod (q₀ ^ k))) o ≠
      (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) (B₂ o) + ((1 : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) o) ≤ sc'.τ / 4 := by
    refine le_trans (le_of_eq ?_) (hO.trans h_mem_426)
    congr 1
    funext o
    simp only [exists_uniform_adjoint_residual_bound, Nat.cast_one, one_mul]
  have hd := OppositeUnipotentFactorization.coprime_ultrascale_estimate w J₂ J' le_rfl (fun P _ => Nat.coprime_one_left P) hB₂.1 hcard h_loc_480.1 h_loc_15458
    (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) hL.1 hpr
  have hUV : Indep (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂ :=
    Indep.mono h_arg_10602.symm h_loc_7865 (FiniteMeasureModels.random_variable_relation_refl _)
  have h_loc_20441 := Indep.mono h_arg_10602.symm h_loc_16870 (FiniteMeasureModels.random_variable_relation_refl B₂)
  have h_loc_25011 : Indep (fun o => B₂ o + (((valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Indep.mono hL.2 (FiniteMeasureModels.random_variable_relation_refl _) h_loc_7865
  have h_loc_24493 := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) h_loc_25011 (J₂.fix _ hL.1)).2
  have h_loc_12242 : Loc (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Loc.exi_114 h_ne_zero_1238.1 (h_loc_20584.1.smooth_curve_pair_function hUX)
  have h_le_936 : H (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) ≤ 2 * sc.T := by
    have h1 := joint_entropy_le_add h_ne_zero_1238.1 (h_loc_20584.1.smooth_curve_pair_function hUX)
    have h2 := entropy_le_of_observable h_loc_20584.1 hUX
    have h3 : H B = Real.log Q := by rw [h_ne_zero_1238.H, ZMod.card]
    have h4 : H X ≤ Real.log Q := by
      rw [h_loc_20584.H, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) (by exact_mod_cast h_le_313)
    linarith only [h1, h2, h3, h4, h_loc_2990, pol_110]
  have analytic_polynomial_condition_94 : H B₂ ≤ 2 * sc.T := by
    rw [hB₂.H, ZMod.card, Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity)]
    exact h_loc_14299
  have hΛ : (1 : ℝ) ≤ sc.T ^ (c₁ + 2) := one_le_pow₀ pol_110
  have h_loc_19016 := OppositeUnipotentFactorization.cartier_image_condition.polar_cone_parameter_bound w.A h_loc_12242 hB₂.1 h_loc_480.1.1 hUV h_loc_20441 (J₂.mean _ hL.1) (J'.mean _ h_loc_480.1)
    (J'.fix _ h_loc_480.1) hΛ h_le_126 h_le_936 analytic_polynomial_condition_94 hd h_loc_7251 (by rw [h_loc_24493]; linarith only [h_le_126])
  have hfin : matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
      matrix_family_bilinear_form (J'.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) := by
    rw [hJ']
    have h_subset_127 : Indep B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s) := Indep.mono hBX (FiniteMeasureModels.random_variable_relation_refl _) hUX
    rw [(independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) h_subset_127).1]
    have h1 := pairing_box_add_of_opposite (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))
    have h2 := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) (Indep.mono h_loc_480.2 (FiniteMeasureModels.random_variable_relation_refl _) hUX) (J.fix _ h_loc_480.1)).2
    linarith only [h1, h2]
  have hp0 : 0 ≤ p := by positivity
  have h_loc_22142 : p ≤ (sc.T ^ (4 * (4 * c₁ + 16)))⁻¹ := by
    have hme_102 : sc.T ^ (4 * (4 * c₁ + 16)) ≤ sc.T ^ (pre_100 + 4 * (4 * c₁ + 16) + 4) :=
      pow_le_pow_right₀ pol_110 (by omega)
    have hm : (q₀ : ℝ) ^ m * sc.T ^ (4 * (4 * c₁ + 16)) ≤ Q :=
      le_trans (mul_le_mul_of_nonneg_left hme_102 (by positivity)) one_sub_commutes_ad
    rw [hp, Nat.cast_pow, div_le_iff₀ h_lt_421, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hm
  have hnum := scale_error_absorption_1 (cF := h_arg_2628) h_loc_22210 hT' lie_bracket_eq_zero_of_ne hp0 h_loc_22142
  linarith only [hfin, h_loc_19016, hnum]

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FinitePrimeSelection
