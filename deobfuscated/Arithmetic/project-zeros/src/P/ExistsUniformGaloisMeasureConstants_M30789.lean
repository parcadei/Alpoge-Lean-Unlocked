module
public import P.AffineSystemOfIntegerScale_M01505
public import P.AdjointIntertwining_M75518
public import P.InvariantApproximationCastEq_M92972
public import P.FamilyCoordinateLeRank_M49100
public import P.FiniteBallConditionMono_M29408
public import P.IntegrableIndicatorInvIoc_M45220
public import P.FiniteMeasureScaleBounds_M03453
public import P.ScaleStepHypotheses_M34784
public import P.EventuallyScaleStepBound_M67811
public import P.LocalBoundOfParityAndScale_M43779
public import P.UltrascaleModularBounds_M00699
public import P.RootWeightBounds_M47732
public import P.RootIntervalSupport_M41123
public import P.LogMulLeOfFactorialBound_M96641
public import P.MatrixParameterInequality_M35249
public import P.LargeScaleErrorEstimate_M98455
public import P.IsIntegralOfPrimeLocalTests_M34309
public import P.CardAdmissibleScale_M69336

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open Classical

set_option maxHeartbeats 800000 in
theorem exists_uniform_galois_measure_constants (hH : galois_field_measure_condition) : ∃ (h_arg_3977 C₀ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {h₀ N G eq eq₁ e'' : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {h_loc_23096 : Φ × Fin (sc.n + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν U δ δ₁ NaturalMatrixEmbedding h_arg_120 : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    FiniteScaleParameters h η (1 / 20) sc.n k₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_arg_11094 →
    matrix_family_prime_weight_condition.RootScaleBounds w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) h_loc_23096 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ NaturalMatrixEmbedding → D ≤ h * Fintype.card (Φ × Fin (sc.n + 1)) * NaturalMatrixEmbedding →
    0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ ν → 0 ≤ h_arg_120 → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * h_arg_120 → h_arg_120 ≤ Θ →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    (eq : ℝ) * Real.log 2 ≤ h_arg_11094 → eq₁ ≤ eq → sc.n ≤ eq →
    e'' + 3 * coordinates_of_weight_operator (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    6 * sc.n + (G + 1) * sc.n + 2 * sc.n ≤ e'' →
    10 ^ 5 * (eq : ℝ) * Real.log sc.T ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Θ ^ 1000 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (10 : ℝ) ^ 5 ≤ 2 ^ h₀ → (2 : ℝ) ^ h₀ ≤ h_arg_11094 → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)) ≤ 1 →
    K * 2 ^ h₀ * (δ + Real.sqrt η) ≤ 1 →
    measure_parameter_bounds w sc h η sc.n (Λ := Fin N × finite_family_type_1 Φ (1 / 20) sc.n h₀) (fun α => indexed_scale_count η (1 / 20) sc.n h₀ α.2)
      (fun s => 6 * sc.n + (G + 1) * s) (K * (NaturalMatrixEmbedding + sc.n * h_arg_120 + sc.n)) sc.n
      (Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
      (3 * sc.n * Real.log sc.Y) (U - Θ ^ 500) (K * 2 ^ h₀ * (δ + Real.sqrt η)) := by
  obtain ⟨h_arg_12463, C₁, C, integral_finset, h_arg_12345⟩ := exists_admissible_integral_estimate hH
  obtain ⟨h_arg_14243, C₂, h_loc_7240⟩ := root_family_estimate hH
  obtain ⟨arithmetic_analytic_parametrization_base_change, h_loc_7245⟩ := exists_modular_divisibility_exponent
  obtain ⟨cf, h_loc_9256⟩ := exists_residue_family_exponent
  obtain ⟨h_arg_10857, C₃, hSup⟩ := scale_step_index_bound hH
  obtain ⟨h_arg_10018, C₄, h_arg_1728⟩ := eventually_scale_step_bound hH
  obtain ⟨h_arg_1047, h_cont_130⟩ := ultrascale_modular_bounds (arithmetic_analytic_parametrization_base_change + cf + 10 ^ 6)
  refine ⟨h_arg_12463 + h_arg_14243 + h_arg_10857 + h_arg_10018 + h_arg_1047, C₁ + C₂ + C₃ + C₄ + (arithmetic_analytic_parametrization_base_change + cf + 10 ^ 6), 10 ^ 12 * (C + 1),
    by linarith only [integral_finset], ?_⟩
  intro ce hce
  obtain ⟨c₁, hE⟩ := h_arg_12345 ce (by omega)
  obtain ⟨c₂, hS⟩ := h_loc_7240 ce (by omega)
  obtain ⟨c₃, hU⟩ := hSup ce (by omega)
  obtain ⟨c₄, hW⟩ := h_arg_1728 ce (by omega)
  obtain ⟨h_loc_8047, hF⟩ := h_cont_130 ce (by omega)
  refine ⟨c₁ + c₂ * 40 + c₃ + c₄ + h_loc_8047 + arithmetic_analytic_parametrization_base_change + cf + (⌈C⌉₊ + 1) * 10 ^ 7, ?_⟩
  intro B x h_arg_11094 Θ w sc h η h₀ N G eq eq₁ e'' Φ _ _ _ h_loc_23096 k₀ D R o ν U δ δ₁ NaturalMatrixEmbedding h_arg_120 hx hSt hN hk₀ hX h_loc_2340
    dedekind_valuation double_le_scaled_pow hlo_118 h_loc_5105 hD0 h_loc_10102 h_le_2492 h_le_5763 h_le_1001 h_le_8337 h_loc_5653 h_arg_9258 h_loc_14183 h_arg_9155 prime_bound_le hδ1 h_le_1655 h_le_3342 h_arg_2805 h_arg_3235 hneq he''
    bounded_integral_weighted_coeff hG hnn hN1 hN2 h_le_3732 h_loc_110 h_le_3798 h_ne_zero_472 h_loc_6184
  obtain ⟨h_loc_22471, he, h_le_3076, h_le_5352, h_le_6472, -, h_loc_2635, -, theta_pow_le_scale_1, h_loc_2794⟩ :=
    hF hx (hSt.mono hx (by omega) (by omega) le_rfl)
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := h_loc_22471.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) continuous_matrix_eq_2
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2
  have h_loc_4601 := RealGrowth_1.log_large_parameter_ge_thousand continuous_matrix_eq_2
  have hΘ : (100 : ℝ) ≤ Θ := hSt.step.ge
  have h_loc_14507 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_le_881 : h_arg_11094 ≤ Θ := hSt.theta_lower_bound
  have h_le_7845 : Θ ^ (10 ^ 6 : ℕ) ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) :=
    (pow_le_pow_right₀ h_loc_14507 (by omega)).trans theta_pow_le_scale_1
  have hps := RealGrowth_1.theta_pow_le_small_power hΘ h_le_7845
  have exists_ad_nilpotent_eigenvector_of_row_pairings := RealGrowth_1.theta_power_mul_constant_le_rpow continuous_matrix_eq_2 hΘ h_le_7845
  have h_le_999 : ∀ k ≤ 2000, Θ ^ k * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_loc_14507 hk) (by positivity)) exists_ad_nilpotent_eigenvector_of_row_pairings
  have exc_101 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have htT : sc.T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ sc.T := by
    have h1 := RealGrowth_1.small_rpow_le_rpow continuous_matrix_eq_2 (a := 999 / 1000) (by norm_num)
    have e : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
      rw [← Real.rpow_add adj_101]; norm_num
    have : (10 : ℝ) ^ 100 ≤ sc.T ^ (999 / 1000 : ℝ) := by
      linarith only [h1, hps, mul_le_mul_of_nonneg_right (one_le_pow₀ h_loc_14507 : (1 : ℝ) ≤ Θ ^ 1000) (by norm_num : (0 : ℝ) ≤ 10 ^ 100)]
    calc _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by gcongr
      _ = sc.T := e.symm
  have h_loc_16353 : sc.T ^ (10 ^ 6 : ℕ) ≤ h := (pow_le_pow_right₀ pol_110 (by omega)).trans h_loc_2794
  have h_loc_10906 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_loc_16353
  have log_height_linear_family : 0 < h := by linarith only [h_loc_10906]
  have h_le_8753 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h_loc_10906)
  have h_le_7425 : Real.log sc.T ≤ h_arg_11094 := h_le_8753.trans hSt.hT
  have h_loc_2689 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log adj_101 (by linarith only [h_le_3076, h_le_5352, h_le_6472])
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.step.measure_eq_of_bound
  have h_loc_1916 : (sc.n : ℝ) ≤ h_arg_11094 := RealGrowth_1.le_of_mul_le_of_one_le_1 (by linarith only [h_loc_4601, h_loc_2689]) (by positivity) hSt.log_growth_bound_1
  have uniform_point_valuation_bound := RealGrowth_1.le_of_mul_le_of_one_le_1 (by linarith only [h_loc_4601, h_le_8753]) (by positivity) hSt.mul_log_height_le_dim
  push_cast at uniform_point_valuation_bound
  have h_le_1542 : C * 10 ^ 7 ≤ sc.n := by
    linarith only [uniform_point_valuation_bound, Nat.le_ceil C, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) c₃,
      Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_loc_8047, Nat.cast_nonneg (α := ℝ) arithmetic_analytic_parametrization_base_change,
      Nat.cast_nonneg (α := ℝ) cf]
  have h_loc_18152 : (arithmetic_analytic_parametrization_base_change : ℝ) + cf ≤ sc.n := by
    linarith only [uniform_point_valuation_bound, Nat.cast_nonneg (α := ℝ) ⌈C⌉₊, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂,
      Nat.cast_nonneg (α := ℝ) c₃, Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_loc_8047]
  have hM : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) ≤ Θ := hSt.step.names
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (sc.n + 1)) := by exact_mod_cast Fintype.card_pos
  have hη := hSt.inv_sq_pos
  have h_loc_23530 : η ≤ 1 / 10000 := hSt.step.error_le_inv_two_pow
  have h_le_2539 : η⁻¹ ≤ Θ := hSt.step.eta
  have hP : (2 : ℝ) ^ h₀ ≤ Θ := h_loc_110.trans h_le_881
  have hP1 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have h_loc_17032 := RealGrowth_1.card_admissible_scale Φ sc.n
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have h_le_6669 : (eq : ℝ) * Real.log 2 ≤ Θ := h_arg_2805.trans h_le_881
  have hK0 : (10 : ℝ) ^ 12 ≤ 10 ^ 12 * (C + 1) := by linarith only [integral_finset]
  have h_le_2865 := Real.sqrt_nonneg (sc.n * (δ + δ₁ + Real.sqrt η))
  have hsr := Real.sqrt_nonneg (sc.n / 2 ^ h₀)
  obtain ⟨hKs, hKr⟩ := RealGrowth_1.scaled_summands_le_one hK0 (mul_nonneg (by positivity) h_le_2865) hsr h_ne_zero_472
  have h_lt_554 := Real.sqrt_nonneg η
  have h_le_6700 : 2 ^ h₀ * (δ + Real.sqrt η) * 10 ^ 12 ≤ 1 :=
    (RealGrowth_1.scaled_summands_le_one hK0 (mul_nonneg (by positivity) (add_nonneg prime_bound_le h_lt_554)) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact h_loc_6184)).1
  have h_loc_3051 : 0 ≤ o₁ sc := Real.rpow_nonneg adj_101.le _
  have h_le_7136 : o₁ sc * (Θ * 10 ^ 10) ≤ 1 := RealGrowth_1.negative_rpow_mul_theta_le_one continuous_matrix_eq_2 hΘ h_le_7845
  have h_loc_4897 : (0 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_le_8218 : Θ * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := by simpa using h_le_999 1 (by norm_num)
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_loc_15020 : (sc.n : ℝ) ≤ Θ := h_loc_1916.trans h_le_881
  have h_loc_20976 : (sc.n : ℝ) * 1000 ≤ Θ := by
    linarith only [mul_le_mul_of_nonneg_left (h_loc_4601.trans h_loc_2689) form_nonneg_of_mem, hSt.log_growth_bound_1, h_le_881]
  have h_loc_14937 : (10 : ℝ) ^ 7 ≤ Θ := by linarith only [h_le_1542, integral_finset, h_loc_15020]
  have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) continuous_matrix_eq_2
  have h_le_629 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_6185 : Real.log sc.T ≤ Θ := h_le_7425.trans h_le_881
  have h_le_3447 : η ≤ 1 := by linarith only [h_loc_23530]
  have h_loc_19018 := RealGrowth_1.le_sqrt_of_mem_unit_interval hη.le h_le_3447
  have h_loc_24386 : 0 ≤ δ + δ₁ + Real.sqrt η := by linarith only [prime_bound_le, h_le_1655, h_lt_554]
  have h_loc_22427 : η ≤ Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) := by
    refine h_loc_19018.trans (Real.sqrt_le_sqrt ?_)
    exact le_trans (h_loc_19018.trans (by linarith only [prime_bound_le, h_le_1655])) (le_mul_of_one_le_left h_loc_24386 (by linarith only [hn2]))
  have h_mem_419 : o₁ sc ≤ η := RealGrowth_1.error_le_eta_of_scaled_bound hη h_le_2539 h_loc_3051 h_le_7136
  have hOr : o₁ sc ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
    RealGrowth_1.error_le_sqrt_ratio h_loc_14507 (by linarith only [hn2]) (by positivity) hP h_loc_3051 h_le_7136
  have h_loc_15053 : o₁ sc ≤ 1 := by linarith only [h_mem_419, h_le_3447]
  have h_loc_25213 : 10 ^ 5 * Real.log sc.T ^ 2 ≤ sc.n := by
    have hq : (sc.n : ℝ) ≤ eq := by exact_mod_cast hneq
    have e1 : (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ sc.n * sc.n := by
      calc (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ eq * (10 ^ 5 * Real.log sc.T ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 10 ^ 5 * eq * Real.log sc.T ^ 2 := by ring
        _ ≤ sc.n ^ 2 := hnn
        _ = sc.n * sc.n := by ring
    exact le_of_mul_le_mul_left e1 (by linarith only [hn2])
  obtain ⟨level_ne_one, h_loc_4062, h_le_352⟩ := RealGrowth_1.finite_family_card_bounds_1 Φ sc.n h₀ h_le_3732
  obtain ⟨s₁, hA₁⟩ := hE hx (hSt.mono hx (by omega) (by omega) le_rfl) hN hX h_loc_2340 dedekind_valuation double_le_scaled_pow hlo_118 h_loc_5105 hD0 h_loc_10102
    h_le_1001 h_le_8337 prime_bound_le hδ1 h_le_1655 h_le_3342 h_loc_5653 h_loc_14183 h_arg_9155 h_arg_2805 h_arg_3235 he'' bounded_integral_weighted_coeff
  have h_loc_1373 : ((2 ^ (h₀ + 1) * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) : ℕ) : ℝ) ≤ Θ ^ 40 := by
    push_cast; rw [h_loc_17032, pow_succ]; exact RealGrowth_1.product_le_large_power hΘ (by positivity) hP (by positivity) hM form_nonneg_of_mem h_loc_15020
  have h_loc_1692 := ScaleStepHypotheses.pow (j := 40) hx (by norm_num) h_loc_1373
    (hSt.mono (c' := c₂ * 40) (C₀' := C₂) hx (by omega) (by omega) le_rfl)
  have h_loc_24511 : sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U - Θ ^ 20 := by
    linarith only [dedekind_valuation, h_le_999 20 (by norm_num), pow_nonneg h_loc_4897 20]
  have h_le_973 : U - Θ ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by linarith only [double_le_scaled_pow, pow_nonneg h_loc_4897 20]
  have h_le_7410 : 0 ≤ (coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1) :=
    add_nonneg (mul_nonneg (by positivity) hD0) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [integral_finset]) log_height_linear_family.le) (by positivity)) (by positivity)) (by linarith only [h_arg_9258]))
  have h_loc_17033 : (coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1) ≤ h * Θ ^ 40 := by
    rw [RealGrowth_1.coe_weight_coordinates_twentieth, RealGrowth_1.scale_threshold_one_twentieth, h_loc_17032]
    exact RealGrowth_1.is_term_conditional_prod hΘ integral_finset h_le_1542 h_loc_15020 (by positivity) hM log_height_linear_family.le hD0 h_loc_10102 h_arg_9258 h_arg_9155
  have h_le_7030 : 0 ≤ Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_le_1001) (mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101.le _))
  have h_loc_11602 : Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := RealGrowth_1.scaled_error_le_inv_sqrt continuous_matrix_eq_2 hΘ h_le_7845 h_le_1001 h_le_8337
  have h_le_4119 : 0 ≤ Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := Real.sqrt_nonneg _
  have h_le_2923 : Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) ≤ 1 := RealGrowth_1.sqrt_scaled_product_le_one hP1 hKs
  have h_le_4609 : e'' ≤ eq := by omega
  have h_loc_6153 : (e'' : ℝ) * Real.log 2 ≤ h_arg_11094 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_4609) (Real.log_nonneg one_le_two)) h_arg_2805
  obtain ⟨e', h_le_734, h_arg_11524, s₂, hA₂⟩ := hS hx h_loc_1692 (fun α => root_certificate_of_admissible_scale hN α) le_rfl h_loc_24511 h_le_973
    (by positivity) le_rfl h_le_7410 h_loc_17033 h_le_7030 h_loc_11602 h_le_4119 h_le_2923 h_loc_6153 (by omega) h_le_3798 s₁
  have h_le_2868 : 7 * sc.n + (G + 1) * sc.n ≤ e' := by linarith only [hG, h_arg_11524]
  have h_le_8415 : e' ≤ eq := le_trans h_le_734 h_le_4609
  have hqz : Real.log ((2 ^ e' : ℕ) : ℝ) ≤ eq * Real.log 2 := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_8415) (Real.log_nonneg one_le_two)
  have tan_101 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_loc_14914 := (hW (w := w) (M := 0) (m := sc.n) (U := U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by linarith only [double_le_scaled_pow, htT, h_le_6185, h_le_8218, pow_nonneg h_loc_4897 20, pow_nonneg h_loc_4897 40, exc_101]))
  have h_le_7055 : sc.e ≤ (sc.T ^ arithmetic_analytic_parametrization_base_change)⁻¹ := he.trans (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_le_5672 : 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow]
    have h5 : 5 * sc.n ≤ e' := le_trans (by omega) (le_trans (Nat.le_add_right _ _) h_le_2868)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (Real.log_nonneg one_le_two)
  have coordinate_height_bound_one : 1 ≤ (eq : ℝ) * Real.log 2 := by
    have h_loc_24483 : (2 : ℝ) ≤ eq := by exact_mod_cast (le_trans hSt.step.measure_eq_of_bound hneq)
    linarith only [mul_le_mul h_loc_24483 exc_100.le (by norm_num) (Nat.cast_nonneg eq)]
  have h_loc_3665 : (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) =
      Fintype.card (Φ × Fin (sc.n + 1)) * (1200 * sc.n + 1) * 2 ^ h₀ := by
    rw [Fintype.card_prod (AdmissibleScale Φ (1 / 20) sc.n), Fintype.card_fin]; push_cast; rw [h_loc_17032]
  have hct := RealGrowth_1.matrix_reduction_of_auxiliary_bounds hΘ (by positivity) hM form_nonneg_of_mem h_loc_15020 (by positivity) hP tan_101 h_le_6669
  have h_le_2608 : (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_loc_3665]; linarith only [hct, h_le_999 110 (by norm_num), exc_101]
  have h_loc_25005 : (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤ sc.T :=
    le_trans h_le_2608 (by linarith only [htT, exc_101])
  have h_loc_23653 : (Θ ^ 40) ^ 4 ≤ sc.T / 2 := by
    rw [← pow_mul]; linarith only [h_le_999 160 (by norm_num), htT, exc_101]
  have hdk := RealGrowth_1.scaled_product_le hΘ (by positivity) hP h_le_7410 h_loc_17033 h_loc_10906 (h_le_999 41 (by norm_num))
  have h_loc_19600 : h * sc.T ^ (1 / 1000 : ℝ) ≤ h * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [htT, exc_101, h_le_629]) log_height_linear_family.le
  have h_loc_18474 : 2 ^ h₀ * ((coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1) + h) ≤
      h * sc.T ^ 2 / 10 ^ 10 := by
    have h_loc_24386 : 0 ≤ 2 ^ h₀ * ((coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_le_7410 log_height_linear_family.le)
    linarith only [hdk, h_loc_19600, h_loc_24386]
  have h_mem_2319 : Real.log ((2 ^ e' : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hqz, h_le_6669, h_le_6185, dedekind_valuation, h_le_8218, h_le_999 20 (by norm_num), h_le_999 40 (by norm_num), exc_101]
  have hh₀ : (h₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hP
  have h_loc_24255 : (arithmetic_analytic_parametrization_base_change : ℝ) ≤ Θ := by linarith only [h_loc_18152, h_loc_15020, Nat.cast_nonneg (α := ℝ) cf]
  have height_bound_prod : ((arithmetic_analytic_parametrization_base_change : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ 91 * Θ ^ 2 := by
    calc ((arithmetic_analytic_parametrization_base_change : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ (91 * Θ) * Θ :=
          mul_le_mul (by linarith only [h_loc_24255, hh₀, hΘ]) h_le_6185 h_ne_zero_849 (by linarith only [hΘ])
      _ = 91 * Θ ^ 2 := by ring
  have h_le_2395 : 3 * sc.n * Real.log sc.Y + (arithmetic_analytic_parametrization_base_change + 60 + 30 * h₀) * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hSt.log_growth_bound_1, h_le_881, height_bound_prod, dedekind_valuation, h_le_8218, h_le_999 20 (by norm_num), h_le_999 40 (by norm_num), h_le_999 2 (by norm_num), exc_101]
  have hUt : U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [double_le_scaled_pow, h_le_6185, h_le_8218, pow_nonneg h_loc_4897 20, pow_nonneg h_loc_4897 40, exc_101]
  obtain ⟨s₃, h_loc_3071⟩ := h_loc_7245 h_loc_22471 h_le_7055 h_loc_14914.1 (fun α => dyadic_root_affine_relation_1 h₀ (fun x => root_certificate_of_admissible_scale hN x) α)
    hN.h_pos hN.one_le_rank h_le_3732 h_le_5672 hqz coordinate_height_bound_one h_loc_14914.2 h_le_2608 h_loc_2635 h_loc_23653 h_loc_25005 h_loc_18474 h_mem_2319 h_le_2395 hUt s₂
  have h_loc_12376 := hU (w := w) (M := 0) (m := sc.n) (k₀ := 0)
    (U := U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith only [hSt.hundred_le]) le_rfl
    (by linarith only [double_le_scaled_pow, h_le_6185, h_le_8218, pow_nonneg h_loc_4897 20, pow_nonneg h_loc_4897 40, exc_101, h_ne_zero_849])
  have hef : sc.e ≤ (sc.T ^ cf)⁻¹ := he.trans (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_loc_9582 : Real.log (8 * Real.exp (-((0 : ℤ) * η))) = 3 * Real.log 2 := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h_loc_21033 : (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_loc_9582]; push_cast; rw [Real.log_pow]
    have h7 : ((7 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ (e' : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_add_right _ _) h_le_2868) (Real.log_nonneg one_le_two)
    push_cast at h7
    linarith only [h7, mul_le_mul_of_nonneg_left exc_100.le form_nonneg_of_mem, form_nonneg_of_mem]
  have uniform_points_of_dehomogenization : ∀ s ≤ sc.n, (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤
      ((6 * sc.n + (G + 1) * s : ℕ) : ℝ) * Real.log 2 := by
    intro s hs
    rw [h_loc_9582]; push_cast
    have : (6 * sc.n : ℝ) * Real.log 2 ≤ (6 * sc.n + (G + 1) * s) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ (G + 1) * s := by positivity
                                     linarith only [this]) (Real.log_nonneg one_le_two)
    linarith only [this, mul_le_mul_of_nonneg_left exc_100.le form_nonneg_of_mem, form_nonneg_of_mem]
  have integral_base_eq : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    have hq : 1000 * Real.log sc.T ≤ Real.log sc.T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right h_loc_4601 h_ne_zero_849]
    have hl : Real.log (sc.T ^ 4) ≤ Real.log ((2 : ℝ) ^ sc.n) := by
      rw [Real.log_pow, Real.log_pow]; push_cast
      linarith only [h_loc_25213, hq, h_ne_zero_849, mul_le_mul_of_nonneg_left exc_100.le form_nonneg_of_mem]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have h_le_4884 : ∀ s ≤ sc.n, (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    intro s hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h_le_3485 : (G + 1) * s ≤ (G + 1) * sc.n := Nat.mul_le_mul_left _ hs
    have hle : 6 * sc.n + (G + 1) * s + sc.n ≤ e' := by linarith only [h_le_3485, h_le_2868]
    calc (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ 2 ^ (6 * sc.n + (G + 1) * s) * 2 ^ sc.n :=
          mul_le_mul_of_nonneg_left integral_base_eq (by positivity)
      _ = 2 ^ (6 * sc.n + (G + 1) * s + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) hle
  have h_loc_15806 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_loc_14507) hN1
  have h_loc_1546 : 1 ≤ N := by exact_mod_cast h_loc_15806
  have h_loc_13970 : (Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_right h_loc_4062 tan_101
    have e2 : Θ ^ 110 ≤ Θ ^ 1000 := pow_le_pow_right₀ h_loc_14507 (by norm_num)
    linarith only [e1, hct, e2, hps, Real.rpow_nonneg adj_101.le (1 / 10 ^ 5 : ℝ)]
  have h_loc_18819 : (N * Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc]; exact RealGrowth_1.mul_le_small_rpow pol_110 (Nat.cast_nonneg _) hN2 (mul_nonneg (by positivity) tan_101) h_loc_13970
  have h_loc_17465 : (N * Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T := le_trans h_loc_18819 (by linarith only [htT, exc_101])
  have h_le_7064 : (N : ℝ) ≤ sc.T := by
    refine le_trans hN2 ?_
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_le_8042 : (Θ ^ 40) ^ 4 + sc.T⁻¹ ≤ sc.T / 2 := by
    rw [← pow_mul]; have := inv_le_one_of_one_le₀ pol_110
    linarith only [h_le_999 160 (by norm_num), htT, exc_101, this, h_ne_zero_1243]
  have h_le_6158 : ((Θ ^ 40) ^ 4 + sc.T⁻¹) ^ 2 ≤ N := RealGrowth_1.nested_power_sq_le_size hΘ pol_110 hN1
  have h_le_3289 : 0 ≤ 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)) (Real.sqrt_nonneg _))) h_loc_3051
  have h_loc_12921 : 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc ≤ 2 := RealGrowth_1.sqrt_error_estimate hP1 hη.le h_loc_22427 hKs hsr hKr h_loc_15053
  have h_le_3686 : 0 ≤ Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) h_le_7030) (Real.rpow_nonneg adj_101.le _))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr adj_101.le))
  have h_loc_8794 : Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ ≤ 1 :=
    RealGrowth_1.weighted_error_sum_le_one continuous_matrix_eq_2 hΘ h_le_7845 h_le_7030 h_loc_11602
  have h_loc_6445 := IntegrableLogBounds.modular_integral_error_bound h_loc_22471 h_loc_10906 hSt.inv_sq_pos (hSt.step.error_le_inv_two_pow.trans_eq (by norm_num)) h_le_3289 s₃
  have exponential_coordinates : (Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) ≤ Θ ^ 4 := by
    have e1 : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) * (1200 * sc.n + 1) * 2 ^ h₀ ≤ Θ * (1201 * Θ) * Θ := by
      gcongr; linarith only [h_loc_15020, h_loc_14507]
    have e2 : Θ * (1201 * Θ) * Θ ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      have : Θ * (1201 * Θ) * Θ = 1201 * Θ ^ 3 := by ring
      rw [this, show Θ ^ 4 = Θ ^ 3 * Θ by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (1201 : ℝ) ≤ Θ by linarith only [h_loc_14937]) h3]
    linarith only [h_loc_4062, e1, e2]
  have h_mem_2169 := RealGrowth_1.isi_100 continuous_matrix_eq_2 hΘ hps htT h_loc_15806 hN2 (Nat.cast_nonneg _) exponential_coordinates form_nonneg_of_mem
    (by linarith only [h_loc_20976, hΘ]) h_le_3289 h_loc_12921 h_le_3686 h_loc_8794 h_ne_zero_849 h_le_6185
  have hlg := RealGrowth_1.log_mul_le_of_factorial_bound continuous_matrix_eq_2 h_loc_16353
  have h_loc_8549 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_loc_10906 (one_le_pow₀ pol_110))
  have h_loc_4047 : (N : ℝ) * (2 ^ h₀ * ((coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1) + h) +
      sc.T ^ 6 * Real.log (h * sc.T ^ 2)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    have h_loc_24386 : 0 ≤ 2 ^ h₀ * ((coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_le_7410 log_height_linear_family.le)
    refine RealGrowth_1.multiplier_growth_bound pol_110 (Nat.cast_nonneg _) h_le_7064 h_loc_24386 ?_ h_loc_8549 hlg
    have h_loc_10537 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by linarith only [htT, exc_101]
    calc _ ≤ (2 ^ h₀ * ((coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1) + h) * 10 ^ 150) * sc.T := by
          have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 20 ≤ 10 ^ 150 by norm_num) (mul_nonneg h_loc_24386 adj_101.le)
          linarith only [this]
      _ ≤ (h * sc.T ^ (1 / 1000 : ℝ)) * sc.T := mul_le_mul_of_nonneg_right hdk adj_101.le
      _ ≤ (h * sc.T) * sc.T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_10537 log_height_linear_family.le) adj_101.le
      _ = h * sc.T ^ 2 := by ring
  have h_mem_1778 : 1 ≤ (800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc) * Real.sqrt (Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1))) +
      Real.sqrt (Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) +
      (Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹) := by
    have hs1 : 1 ≤ Real.sqrt (Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) := by
      rw [Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le level_ne_one (by linarith only [form_nonneg_of_mem])
    have := mul_nonneg h_le_3289 (Real.sqrt_nonneg (Fintype.card (finite_family_type_1 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ))
    linarith only [hs1, this, h_le_3686]
  have h_loc_2299 : Real.log ((2 ^ e' : ℕ) : ℝ) + 40 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    linarith only [hqz, h_le_6669, h_le_6185, dedekind_valuation, h_le_8218, h_le_999 20 (by norm_num), h_le_999 40 (by norm_num), exc_101]
  have h_le_2723 : 3 * sc.n * Real.log sc.Y + (cf + 60) * Real.log sc.T ≤
      U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    have hcf : (cf : ℝ) ≤ Θ := by linarith only [h_loc_18152, h_loc_15020, Nat.cast_nonneg (α := ℝ) arithmetic_analytic_parametrization_base_change]
    have h_loc_21127 : ((cf : ℝ) + 60) * Real.log sc.T ≤ 61 * Θ ^ 2 := by
      calc ((cf : ℝ) + 60) * Real.log sc.T ≤ (61 * Θ) * Θ :=
            mul_le_mul (by linarith only [hcf, hΘ]) h_le_6185 h_ne_zero_849 (by linarith only [hΘ])
        _ = 61 * Θ ^ 2 := by ring
    linarith only [hSt.log_growth_bound_1, h_le_881, h_loc_21127, dedekind_valuation, h_le_8218, h_le_6185, h_le_999 20 (by norm_num), h_le_999 40 (by norm_num),
      h_le_999 2 (by norm_num), exc_101]
  have h_le_2248 : U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [double_le_scaled_pow, h_le_6185, h_le_8218, pow_nonneg h_loc_4897 20, pow_nonneg h_loc_4897 40, exc_101, h_ne_zero_849]
  have matrix_submodule_eq : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 ≤ h := by
    have polynomial_relation_iff : 0 < sc.T ^ 2 := by positivity
    have : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 ≤ h * sc.T ^ 2 := by
      have e : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 = sc.T ^ 8 * Real.log (h * sc.T ^ 2) * 10 ^ 12 := by ring
      rw [e]; exact hlg
    exact le_of_mul_le_mul_right this polynomial_relation_iff
  haveI := nonempty_bounded_configuration (r := sc.n) h_le_3732
  haveI : Nonempty (finite_family_type_1 Φ (1 / 20) sc.n h₀) := inferInstanceAs (Nonempty (Φ × _))
  obtain ⟨S', h_loc_11312⟩ := h_loc_9256 (e := fun s => 6 * sc.n + (G + 1) * s) N
    (E := 10 ^ 12 * (C + 1) * (NaturalMatrixEmbedding + sc.n * h_arg_120 + sc.n)) (ρ := sc.n)
    (o' := Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
    (ε' := 10 ^ 12 * (C + 1) * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
    h_loc_22471 hef h_loc_12376.1 (fun α => admissible_affine_relation_system hSt.inv_sq_pos (hSt.step.error_le_inv_two_pow.trans_eq (by norm_num)) le_rfl α)
    hN.h_pos h_loc_21033 hqz coordinate_height_bound_one h_loc_12376.2 uniform_points_of_dehomogenization h_le_4884 h_loc_2635 h_loc_1546 h_loc_18819 h_loc_17465 h_le_7064 h_le_8042 h_le_6158 h_mem_2169 h_loc_4047 h_mem_1778 h_loc_2299 h_le_2723 h_le_2248
    (by rw [RealGrowth_1.coe_weight_coordinates_twentieth, RealGrowth_1.scale_threshold_one_twentieth, h_loc_17032]
        exact RealGrowth_1.matrix_parameter_inequality hP1 h_loc_15806 hM1 hn2 integral_finset log_height_linear_family hD0 h_le_5763 h_le_2492 h_arg_9258 h_le_352 h_loc_8549 matrix_submodule_eq)
    (RealGrowth_1.large_scale_error_estimate h_loc_15806 level_ne_one hn2 (by exact_mod_cast hneq) tan_101 (by linarith only [mul_le_mul_of_nonneg_left h_loc_11107.le (Nat.cast_nonneg (α := ℝ) eq), Nat.cast_nonneg (α := ℝ) eq])
      h_le_3289 h_loc_12921 h_le_3686 h_loc_8794 h_loc_4601 hnn)
    (RealGrowth_1.sqrt_size_mul_weighted_error_bound continuous_matrix_eq_2 hΘ h_le_7845 h_loc_15806 h_le_1001)
    (RealGrowth_1.sqrt_error_le_of_remainder hK0 hP1 hη.le h_loc_22427 hsr h_loc_3051 hOr) s₃ h_loc_6445
  have h_le_1910 : o₁ sc ≤ Real.sqrt η := h_mem_419.trans h_loc_19018
  have h_le_2996 : Θ ^ 499 * 100 ≤ Θ ^ 500 := by
    rw [show Θ ^ 500 = Θ ^ 499 * Θ by ring]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
  refine ⟨S', residue_condition_mono ?_ ?_ (h_loc_11312 _ (h_loc_3071 _ (hA₂ _ (by positivity) hA₁)))⟩
  · have a1 : Θ ^ 20 ≤ Θ ^ 499 := pow_le_pow_right₀ h_loc_14507 (by norm_num)
    have a2 : Θ ^ 40 ≤ Θ ^ 499 := pow_le_pow_right₀ h_loc_14507 (by norm_num)
    have a3 : Θ ≤ Θ ^ 499 := le_self_pow₀ h_loc_14507 (by norm_num)
    linarith only [a1, a2, a3, h_le_2996, h_le_6185, pow_nonneg h_loc_4897 499]
  · rw [pow_succ]
    exact RealGrowth_1.sqrt_eta_perturbation_bound hK0 hP1 prime_bound_le hη.le h_le_3447 h_loc_3051 h_le_1910

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
