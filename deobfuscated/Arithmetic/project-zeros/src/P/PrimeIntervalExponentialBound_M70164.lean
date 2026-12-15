module

public import P.ExistsPrimeIntervalExponent_M39737
public import P.ExistsUniformTranslateCounts_M64598
public import P.ExistsPowerBetweenBounds_M30107
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ValuationMatrixNormLeSqrt_M12812
public import P.FrameMatrixMulApplyMono_M48652
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

set_option maxHeartbeats 800000 in
theorem prime_interval_exponential_bound (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → nonnegative_function_family_bound m a → (∀ j μ, a j μ ≤ 1) → g.is_ball_bound a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q →
    ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.InvariantPairApproximation sc Q a) (B : characteristic_locus → ZMod Q) (X : characteristic_locus → ZMod q), siegel_uniformization_1 (exi_114 B X) →
      matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨block_matrix_complexity_bound, hE⟩ := FinitePrimeSelection.exists_prime_interval_exponent hS (c₁ + 1)
  refine ⟨block_matrix_complexity_bound + 4 * (c₁ + 5) + 2, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_loc_12004 l L h_loc_18130 h_mem_156 a m hm hst h_le_3549 hon hsupp q _ hq Q _ hQ h_loc_2990 J B X hBX
  haveI : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hc : 4 * (c₁ + 5) + 1 ≤ block_matrix_complexity_bound + 4 * (c₁ + 5) + 2 := by omega
  have h_le_6305 : (1 : ℝ) ≤ sc.T ^ (block_matrix_complexity_bound + 4 * (c₁ + 5) + 2) := one_le_pow₀ pol_110
  have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diff_75 : (q₀ : ℝ) ^ m ≤ q := le_trans (le_mul_of_one_le_right (by positivity) h_le_6305) hq
  have hdi_100 : q₀ ^ m ≤ q := by exact_mod_cast h_diff_75
  have hs0 : 0 < q / q₀ ^ m := Nat.div_pos hdi_100 (pow_pos hq₀.pos m)
  haveI : NeZero (q / q₀ ^ m) := ⟨hs0.ne'⟩
  obtain ⟨X', h_loc_17905, h_loc_14888⟩ := ResidueProbability.exists_uniform_translate_counts (d := q₀ ^ m) (s := q / q₀ ^ m) hdi_100 rfl hBX
  have h_loc_1783 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_mem_1226.le (one_le_pow₀ pol_110)) hQ
  have h_le_313 : q₀ ^ m * (q / q₀ ^ m) ≤ Q := by
    have : q₀ ^ m * (q / q₀ ^ m) ≤ q := Nat.mul_div_le q (q₀ ^ m)
    have hq' : q ≤ Q := by exact_mod_cast h_loc_1783
    omega
  have one_sub_commutes_ad : ((q₀ ^ m : ℕ) : ℝ) * sc.T ^ block_matrix_complexity_bound ≤ Q := by
    rw [Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)) (hq.trans h_loc_1783)
  have exi_115 := hE w sc g (FiniteMeasureScaleBounds.mono (by omega) hR)
    (le_trans (pow_le_pow_right₀ (by
      obtain ⟨⟨-, -⟩, -, -, h_loc_22088, -⟩ := hR
      have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
      exact one_le_mul_of_one_le_of_one_le h_le_1699 pol_110) (by omega)) hG)
    q₀ hq₀ h_loc_12004 l L h_loc_18130 h_mem_156 a m hm hst h_le_3549 hon hsupp (q / q₀ ^ m) Q (by rw [← Nat.cast_pow]; exact one_sub_commutes_ad) h_le_313
    h_loc_2990 J B X' h_loc_17905
  obtain ⟨h_ne_zero_1238, h_loc_20584, h_loc_14088⟩ := uniform_pair_iff.1 hBX
  obtain ⟨-, h_loc_6498, h_arg_9206⟩ := uniform_pair_iff.1 h_loc_17905
  have hY := (Indep.finite_polynomial_system_estimate h_ne_zero_1238 h_loc_14088 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hY' := (Indep.finite_polynomial_system_estimate h_ne_zero_1238 h_arg_9206 fun x : ZMod (q₀ ^ m * (q / q₀ ^ m)) =>
    Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have he := hR.1.1
  have h_le_7562 : (sc.T ^ (4 * (c₁ + 5) + 1)) ≤ sc.T ^ (block_matrix_complexity_bound + 4 * (c₁ + 5) + 2) := pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_1694 : (sc.T ^ (block_matrix_complexity_bound + 4 * (c₁ + 5) + 2))⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ :=
    inv_anti₀ (by positivity) h_le_7562
  have h_loc_6163 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := by
    refine le_trans ?_ h_loc_1694
    rw [Nat.cast_pow, div_le_iff₀ h_mem_1226, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hq
  have hK1 : (1 : ℝ) ≤ sc.T ^ (4 * (c₁ + 5) + 1) := one_le_pow₀ pol_110
  have h_loc_7292 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ 1 / 4 := by
    refine h_loc_6163.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans h_loc_22210 (le_self_pow₀ pol_110 (by omega))))
  have h_loc_18042 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ω ≠ exists_uniform_adjoint_residual_bound (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X')) ω) ≤ ((q₀ ^ m : ℕ) : ℝ) / q := by
    refine le_trans (com_125.frame_matrix_mul_apply_mono fun ω h => ?_) h_loc_14888
    intro hc
    apply h
    simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference] at hc ⊢
    rw [hc]
  have hdist := FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w J J hY hY' h_loc_7292 h_loc_18042
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ Real.sqrt sc.T := by
    have := com_125.valuation_matrix_norm_le_sqrt w.A.toNormalizedMeasureAction h_ne_zero_1238 (fun x => x) (T := sc.T) (by linarith)
    simpa using this
  have hab := pairing_sub_profile_bound (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X')))
  rw [matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (J.Y _), matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (J.Y _)] at hab
  have has_matrix_derivative_at_ratio : 0 ≤ dist (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X'))) := dist_nonneg
  have hmul := mul_le_mul h_loc_12245 hdist has_matrix_derivative_at_ratio (Real.sqrt_nonneg _)
  have homogeneous_component_mem_move := (le_abs_self _).trans hab
  have h_le_1624 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
  have h_loc_487 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [sc.linear_count_le_log_cube, one_div_le_one_div_of_le (by norm_num) pol_110]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self he0 pol_110
  have hx0 : 0 ≤ 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ := by
    have := sc.tau_pos; positivity
  have hxK : 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := he.trans h_loc_1694
    have h2 : (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ = (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h_loc_22210
    have h4 : 0 ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by positivity
    have h5 : (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ * (1 / 100) :=
      mul_le_mul_of_nonneg_left h3 h4
    linarith
  have hnum := NonnegativeLogarithm_1.approximation_error_le_inv_pow h_loc_22210 he0 h_le_1624 hx0 hxK
  calc matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
      ≤ matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X'))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) +
        isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) * dist (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X'))) := by linarith [homogeneous_component_mem_move]
    _ ≤ (sc.T ^ (c₁ + 1))⁻¹ + Real.sqrt sc.T * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ) sc.T) :=
        add_le_add exi_115 hmul
    _ ≤ (sc.T ^ c₁)⁻¹ := hnum

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization
