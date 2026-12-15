module

public import P.PrimeResidueTransform_M13618
public import P.LogErrorAbsorption_M57761
public import P.LeOfSqLeSqNonneg_M81948
public import P.LargeScaleParameterBound_M10503
public import P.TranslatedFiberTransform_M76808

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem invariant_pair_log_modulus_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α)) (exh_100 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α)) (h_loc_12507 : siegel_uniformization_1 (exi_114 X A)) :
    w.WeightedFiberEstimate (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A)) (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T) := by
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) continuous_matrix_eq_2
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_arg_1638
  have ha0 : 0 < a := Real.rpow_pos_of_pos adj_101 _
  have h_loc_10277 : a ^ 1000 = sc.T := by
    rw [h_arg_1638, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [h_arg_1638, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_le_7462 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_loc_10277, ← pow_mul] at h
    exact absurd continuous_matrix_eq_2 (not_le.2 h)
  clear continuous_matrix_eq_2
  have harnack_imaginary_part : 1 ≤ a := le_trans (by norm_num) h_le_7462
  have hle_120 : a ^ 1000 ≤ sc.G := by rw [h_loc_10277]; exact sc.cubic_splitting_bound
  have continuous_matrix_eq : 1 ≤ sc.G := le_trans (one_le_pow₀ harnack_imaginary_part) hle_120
  have h_lt_505 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_17569 : (r : ℝ) + ρ₀ ≤ a := hρ
  obtain ⟨-, h_exists_127⟩ := PrimePeriodSums.auxiliary_scale_power_bounds (K := (r : ℝ) + ρ₀) h_le_7462 hle_120 (by positivity) hr0 (by linarith) h_loc_17569
  have h_loc_5131 := RealLog_1.log_error_absorption h_le_7462 hle_120 hr0 h_lt_505 h_loc_17569
  rw [hb]
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have h_le_8295 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left continuous_matrix_eq (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hlo_156 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_7462 10
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans hlo_156 h_le_8295)
  have analytic_condition_12 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  have hS0 : 0 < S₁ := by linarith
  obtain ⟨ω, hω⟩ := PrimePeriodSums.exists_parameter_lambda_ge ((S₁ ^ 9) ^ 140)
  have h_loc_2028 : SeparatedScaleBounds (S₁ ^ 9) S₁ S₁⁻¹ :=
    { bound_refl := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ analytic_condition_12 (by norm_num)))
      power_lower_bound := hS1
      scale_condition_eq := le_self_pow₀ analytic_condition_12 (by norm_num)
      log_identity := pow_le_pow_right₀ analytic_condition_12 (by norm_num)
      inv_scale_le := by rw [one_div]
      inv_le_one_1 := inv_le_one_of_one_le₀ analytic_condition_12
      exists_bounded_degree_coefficients := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum fun α _ => exh_100 α
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_le_7093 : cartier_image_condition (product_siegel_family ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := by
    have h := PrimeMeasureSum.invariant_pair_dimension_bound aev_102 ρ₀ hρ J hnm
    rw [hb] at h
    exact h
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ harnack_imaginary_part (by norm_num)) h_le_8295
  have h_mem_1551 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ analytic_condition_12)
  have hD : a ^ 10 * sc.G ^ 2 + (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ ^ 9 / 10 ^ 9 := by
    have h1 : (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) := by
      have : 0 ≤ S₁ ^ 6 * Real.log (S₁ ^ 9) := mul_nonneg (by positivity) h_mem_1551
      nlinarith
    linarith
  have log_height_rat_cast_le_1 := PeriodResidues.separated_scale_siegel_estimate (q' := Q') h_loc_2028 v ρ₀ (by linarith) harnack_imaginary_part haS hH h_loc_5131 hD h_le_7093
  have happ := log_height_rat_cast_le_1 (exi_114 X A) h_loc_12507
  refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ happ h_loc_5131 hD ?_
  have h_loc_16179 : 2 * ((r : ℝ) + ρ₀) + r + 1 ≤ 4 * a := by linarith
  have h4 : 4 * a * sc.T ≤ S₁ := by
    rw [← h_loc_10277, hS₁]
    have h_loc_102 : (2 : ℝ) ≤ a ^ 9 := le_trans (by linarith) (le_self_pow₀ harnack_imaginary_part (by norm_num))
    have e : 2 * a ^ 10 * a ^ 1000 = (2 * a ^ 9) * (a * a ^ 1000) := by ring
    have hA : 0 ≤ a * a ^ 1000 := by positivity
    have h5 : 4 * a * a ^ 1000 ≤ 2 * a ^ 10 * a ^ 1000 := by
      rw [e]
      nlinarith
    have abv_100 : 2 * a ^ 10 * a ^ 1000 ≤ 2 * a ^ 10 * sc.G := mul_le_mul_of_nonneg_left hle_120 (by positivity)
    linarith
  have h7 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 1 / sc.T := by
    have h_loc_9582 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 4 * a * S₁⁻¹ :=
      mul_le_mul_of_nonneg_right h_loc_16179 (inv_nonneg.2 hS0.le)
    have h_loc_102 : 4 * a * S₁⁻¹ ≤ 1 / sc.T := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hS0 adj_101]
      linarith
    linarith
  have e2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
  rw [e2]
  linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMeasure_2
