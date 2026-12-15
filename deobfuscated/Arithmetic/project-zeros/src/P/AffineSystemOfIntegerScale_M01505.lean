module
public import P.CutOutOverFieldEq_M66266
public import P.RootWeightBounds_M47732
public import P.UltrascaleModularBounds_M00699
public import P.ExistsRootEnumerationBound_M70536
public import P.FiniteMeasureScaleBounds_M03453
public import P.RationalBoxApproximation_M51188
public import P.ResidueConditionMono_M52460
public import P.ExistsUniformPrimeThresholds_M88318
public import P.SeparatedScaleBounds_M23067
public import P.ProfileSelfLe_M68962
public import P.ScaleRootCertificateLeOne_M55310
public import P.FamilySizeLeRadiusAddError_M15019
public import P.LinearCountLeLogCube_M79990
public import P.UltrascaleErrorBounds_M42560

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open Classical

namespace NumberFieldIntegration_1

theorem affine_system_of_integer_scale {P : RootEnumerationCertificate} {m : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0)
    (h : P.AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) : P.AffineRelationSystem m k₀ (integer_threshold η) := by
  unfold RootEnumerationCertificate.AffineRelationSystem at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun j k eva_108 => ?_⟩
  obtain ⟨h0, h1⟩ := h.2.2.2 j k eva_108
  refine ⟨hk₀.trans h0, lt_of_lt_of_le h1 ?_⟩
  unfold matrix_sequence_bound_1.integer_scale integer_threshold
  apply Int.ceil_mono
  apply div_le_div_of_nonneg_right _ hη.le
  exact Real.log_le_log (by norm_num) (by norm_num)

end NumberFieldIntegration_1

set_option maxHeartbeats 800000 in
theorem exists_admissible_integral_estimate (hH : galois_field_measure_condition) : ∃ (h_arg_3977 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
      {h_loc_23096 : Φ × Fin (sc.n + 1) → RootEnumerationCertificate} {k₀ : ℤ} {eq eq₁ e'' : ℕ} {D R o ν h_arg_120 U δ δ₁ : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    FiniteScaleParameters h η (1 / 20) sc.n k₀ → Real.exp (-(k₀ * η)) ≤ h_arg_11094 →
    matrix_family_prime_weight_condition.RootScaleBounds w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) h_loc_23096 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * h_arg_120 → h_arg_120 ≤ Θ →
    (eq : ℝ) * Real.log 2 ≤ h_arg_11094 → eq₁ ≤ eq → e'' + 3 * coordinates_of_weight_operator (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    ∃ s : RationalBoxApproximation w sc h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (fun _ => 2 ^ e'')
        ((coordinates_of_weight_operator (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) * scale_threshold (1 / 20) sc.n * (h_arg_120 + 1))
        (Θ ^ 40) (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η))),
      prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η)) s.y (3 * sc.n * Real.log sc.Y)
        (U - Θ ^ 20) (δ + 2 * Real.sqrt η) := by
  obtain ⟨h_arg_12463, h_arg_1103, C₁, hC₁, hrc⟩ := exists_uniform_scale_constants_2 hH
  obtain ⟨isa_101, hA⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.exists_root_enumeration_bound
  obtain ⟨h_arg_14243, finite_place_sum_of_projective_image⟩ := ultrascale_modular_bounds (h_arg_1103 + isa_101 + 8)
  obtain ⟨h_arg_10857, hsup⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.exists_uniform_prime_thresholds hH
  refine ⟨max h_arg_12463 (max h_arg_14243 h_arg_10857), h_arg_1103 + isa_101 + 8, C₁ + 1, by linarith, ?_⟩
  intro ce hce
  obtain ⟨c₁, h_loc_3479⟩ := hrc ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hsf'⟩ := finite_place_sum_of_projective_image ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨cS, hlo_125⟩ := hsup ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  clear hrc finite_place_sum_of_projective_image hsup
  refine ⟨2 * (c₁ + c₂ + cS + isa_101 + ⌈C₁⌉₊ + 100), ?_⟩
  intro B x h_arg_11094 Θ w sc h η Φ _ _ _ h_loc_23096 k₀ eq eq₁ e'' D R o ν h_arg_120 U δ δ₁ hx hS hN hX h_loc_11894 dedekind_valuation double_le_scaled_pow hlo_118 h_loc_5105 hD0
    h_loc_17854 h_le_1001 h_le_8337 prime_bound_le hδ1 h_le_1655 h_le_3342 h_loc_5653 h_loc_14183 h_loc_15010 heq h_arg_3235 he'' h_loc_13070
  set c₀ : ℕ := c₁ + c₂ + cS + isa_101 + ⌈C₁⌉₊ + 100 with hc₀
  obtain ⟨h_loc_22471, he, h_loc_2794, h_arg_13534, h_le_6472, -, h_loc_4634, h_arg_13986, theta_pow_le_scale_1, h_loc_14470⟩ :=
    hsf' hx (ScaleStepHypotheses.mono hx (by omega) le_rfl le_rfl hS)
  clear hsf'
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_22471.1
  have h_loc_18580 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_3903 : (5000 : ℝ) ≤ Real.log sc.T := FiniteLogSums_2.log_large_scale_lower_bound h_loc_22471.1
  have h_le_5037 : (0 : ℝ) ≤ Real.log sc.T := le_trans (by norm_num) h_loc_3903
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_3767 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_mem_2028 : (100 : ℝ) ≤ h_arg_11094 := hS.hundred_le
  have h_le_881 : h_arg_11094 ≤ Θ := hS.theta_lower_bound
  have hn2 : 2 ≤ sc.n := hS.step.measure_eq_of_bound
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_loc_18580 (h_loc_2794.trans (h_arg_13534.trans h_le_6472))
  have h_le_6454 : (1 : ℝ) ≤ Real.log sc.Y := le_trans (by norm_num) (h_loc_3903.trans hY)
  have h_loc_1916 : (sc.n : ℝ) * 5000 ≤ h_arg_11094 :=
    (mul_le_mul_of_nonneg_left (h_loc_3903.trans hY) form_nonneg_of_mem).trans hS.log_growth_bound_1
  have h_loc_22708 : (sc.n : ℝ) ≤ Θ := le_trans (le_mul_of_one_le_right form_nonneg_of_mem (by norm_num)) (h_loc_1916.trans h_le_881)
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) h_loc_14470
  have h_le_1161 : (0 : ℝ) < h := lt_of_lt_of_le one_pos h_le_3732
  have h_loc_16353 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_loc_18580 h_loc_2794
  have h_le_7647 : Real.log sc.T ≤ Θ := h_loc_16353.trans (hS.hT.trans h_le_881)
  have h_loc_6340 : ∀ a : ℕ, a ≤ 2 * c₀ → (a : ℝ) * Real.log sc.T ≤ sc.n := fun a ha =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) h_le_5037).trans
      ((mul_le_mul_of_nonneg_left h_loc_16353 (Nat.cast_nonneg _)).trans hS.mul_log_height_le_dim)
  have h_loc_7910 : ∀ a N : ℕ, 2 * a ≤ 2 * c₀ → sc.n ≤ N → sc.T ^ a ≤ (2 : ℝ) ^ N := fun a N ha hN' =>
    FiniteLogSums_2.pow_le_two_pow_of_log_le h_loc_18580 h_le_5037 (h_loc_6340 (2 * a) ha) hN'
  have h_loc_6619 : (coordinates_of_weight_operator (1 / 20) sc.n : ℝ) + 1 ≤ h_arg_11094 := FiniteLogSums_2.weight_dimension_succ_le h_loc_1916 h_mem_2028
  have h_loc_1937 : (coordinates_of_weight_operator (1 / 20) sc.n : ℝ) ≤ h_arg_11094 := le_trans (le_add_of_nonneg_right zero_le_one) h_loc_6619
  have h_loc_16275 := FiniteLogSums_2.card_admissible_scale_le_sq hS.step.names (h_loc_6619.trans h_le_881)
  have h_le_6587 : 1 / (1 / 20 : ℝ) ≤ h_arg_11094 := le_trans (by norm_num) h_mem_2028
  have h_le_8536 : Θ ≤ Θ ^ 2 := le_self_pow₀ h_le_5806 (by norm_num)
  have h_le_1350 : 100 * Θ ≤ Θ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΘ h_le_3767
  have h_loc_7810 : ∀ a : ℕ, a ≤ 2 * c₀ → Θ ^ a ≤ sc.T := fun a ha =>
    (pow_le_pow_right₀ h_le_5806 ha).trans hS.step.pow_le
  have h_le_2145 : Θ ^ 2 ≤ sc.T := h_loc_7810 2 (by omega)
  have exc_101 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_le_3823 : Θ ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ h_le_5806 (by omega)).trans (theta_pow_le_scale_1.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)))
  have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
    calc sc.T ^ ((1 / 1000 : ℝ) * ((2 : ℕ) : ℝ)) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_419 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8 := by
    have h4 : (10 : ℝ) ^ 6 ≤ Θ ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 6)
    calc 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 6 * Θ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Θ ^ 8 := by ring
  have h_le_539 : 100 * Θ ≤ Θ ^ 8 := h_le_1350.trans (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) h_le_419)
  have h_le_8218 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_539.trans h_le_3823
  have h_le_8758 : Θ ^ 8 / 16 ≤ U := le_trans (div_le_div_of_nonneg_right h_le_3823 (by norm_num)) dedekind_valuation
  have hS2 : ScaleStepHypotheses ce c₁ h_arg_1103 B x h_arg_11094 (Θ ^ 2) sc h η (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n)) := by
    have h2 : ScaleStepHypotheses ce (c₀ * 2) (h_arg_1103 + isa_101 + 8) B x h_arg_11094 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) := by
      rw [mul_comm]; exact hS
    exact ScaleStepHypotheses.mono hx (by omega) (by omega) le_rfl (ScaleStepHypotheses.pow hx (by norm_num) h_loc_16275 h2)
  obtain ⟨u, -⟩ := h_loc_3479 (e' := e'' + 4 * sc.n) (e₂ := e'' + 2 * sc.n) hx hS2 hN h_loc_1937 h_le_6587 hX h_loc_11894
    (le_trans (div_le_div_of_nonneg_left exc_101 (by norm_num) (by norm_num)) dedekind_valuation) double_le_scaled_pow hlo_118 (h_loc_5105.trans h_le_8536) hD0
    (h_loc_17854.trans (mul_le_mul_of_nonneg_left h_le_8536 h_le_1161.le)) h_le_1001
    (h_le_8337.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))) le_rfl heq prime_bound_le hδ1 h_le_1655 h_le_3342 h_loc_5653 h_loc_14183
    (h_loc_15010.trans h_le_8536) (by omega) (by omega) (by omega)
    (h_loc_13070.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))))
  clear h_loc_3479
  have hX1 : (1 : ℝ) ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have hk : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.initial_index_nonpos
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨hk, hN.inv_sq_pos.le⟩))
  obtain ⟨q₀, h_arg_3603, h_arg_325, h_arg_5341⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊
    (by positivity)
  obtain ⟨h_loc_18237, h_arg_1924⟩ := FiniteLogSums_2.ceil_interval_bounds_1 hX1 h_arg_325 h_arg_5341
  clear h_arg_325 h_arg_5341
  have h_loc_732 : Real.exp (-(k₀ * η)) ≤ Θ := hX.trans h_le_881
  have h_le_7988 : 8 * Θ ≤ sc.T := le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) h_le_3767) h_le_1350) h_le_2145
  have h_loc_12004 : (q₀ : ℝ) ≤ sc.T := h_arg_1924.trans ((mul_le_mul_of_nonneg_left h_loc_732 (by norm_num)).trans h_le_7988)
  have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T := le_trans (by linarith) h_le_7988
  have h_loc_703 := hlo_125 (2 * c₀) (by omega) B x w sc h η sc.n k₀ (integer_threshold η) q₀ (3 * sc.n * Real.log sc.Y)
    (U - 3 * Θ ^ 2 + 30 * Real.log sc.T) hS.exists_normal_closure_valuations h_loc_22471 hN.inv_sq_pos (le_trans hS.step.error_le_inv_two_pow (by norm_num))
    (hN.initial_index_nonpos.trans (Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.inv_sq_pos.le))) h_arg_3603 h_loc_12004
    (FiniteLogSums_2.exp_threshold_gap_le hN.inv_sq_pos hS.step.error_le_inv_two_pow h_loc_18237 h_ne_zero_1243)
    (h_loc_732.trans (h_le_8536.trans h_le_2145))
    (FiniteLogSums_2.inv_scaled_exp_le_tau h_le_1161 hS.exists_normal_closure_valuations.scale_mul_inv_le_tau (h_loc_732.trans (h_le_8536.trans h_le_2145)))
    ((FiniteLogSums_2.exp_integer_threshold_le hN.inv_sq_pos hS.step.error_le_inv_two_pow).trans (le_trans (by norm_num) h_ne_zero_1243))
    (FiniteLogSums_2.threshold_gap_le_scale hN.inv_sq_pos hS.step.eta hN.initial_index_nonpos h_loc_732 (le_trans (by norm_num) hΘ) (h_loc_7810 3 (by omega)))
    le_rfl
    (FiniteLogSums_2.prime_exponent_cost_bound (h_loc_6340 cS (by omega)) (by exact_mod_cast hn2) h_le_6454)
    (FiniteLogSums_2.log_corrected_upper_le_quarter double_le_scaled_pow htT (le_trans (by linarith) h_le_8218) (h_le_7647.trans (le_trans (by linarith) h_le_8218)) h_le_3767)
  have h_loc_3603 : Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) ≤ Θ := by
    rw [FiniteLogSums_2.log_nat_cast_two_pow]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans h_le_881)
  have h_loc_1238 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS.log_growth_bound_1.trans h_le_881) (by norm_num)
  obtain ⟨FilteredSectionBounds, h_ne_zero_368, hQq, h_loc_8283, h_loc_3196⟩ := FiniteLogSums_2.exists_nat_log_mem_interval
    (A := ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) * sc.T ^ 10) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 3 * Θ ^ 2 - 20 * Real.log sc.T)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ pol_110))
    (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have := FiniteLogSums_2.sub_three_sq_bound (a := Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) + 10 * Real.log sc.T +
        1 + 20 * Real.log sc.T) (U := U) (Θ := Θ) (by linarith) h_le_8758 h_le_419 h_le_1350
      linarith)
    (by
      have := FiniteLogSums_2.sub_three_sq_bound (a := 3 * sc.n * Real.log sc.Y + 1 + 20 * Real.log sc.T) (U := U) (Θ := Θ)
        (by linarith) h_le_8758 h_le_419 h_le_1350
      linarith)
  have : NeZero FilteredSectionBounds := ⟨h_ne_zero_368.ne'⟩
  obtain ⟨hs1, h_le_1065, h_loc_9103⟩ := FiniteLogSums_2.degree_bound_lower_estimates (W := Fintype.card (AdmissibleScale Φ (1 / 20) sc.n))
    (E := e'' + 4 * sc.n) h_loc_16275
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans h_le_881)) hΘ
  have h_le_5931 : ((iterated_measure_bound (1 / 20) sc.n).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (le_trans (by norm_num) (iterated_measure_bound_mem_interval hN).1)]; exact (iterated_measure_bound_mem_interval hN).2
  have h_ne_zero_1249 : (0 : ℝ) ≤ ((iterated_measure_bound (1 / 20) sc.n).toNNReal : ℝ) := NNReal.coe_nonneg _
  have hrange := FiniteLogSums_2.weighted_sum_le_of_margin h_ne_zero_1249 h_le_5931 hs1 h_le_1065 pol_110 h_le_7647 hΘ
  have h_le_4798 : Θ ^ 13 ≤ sc.T := h_loc_7810 13 (by omega)
  have h_loc_23471 : (0 : ℝ) ≤ ∑ l, (operator_coordinate_weight (1 / 20) sc.n l : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have h_loc_11380 : ∑ l, (operator_coordinate_weight (1 / 20) sc.n l : ℝ) ≤ (coordinates_of_weight_operator (1 / 20) sc.n : ℝ) + 1 := coordinate_weight_le_add_one hN
  have hρ : (scale_threshold (1 / 20) sc.n : ℝ) ≤ 2 * Θ := by
    unfold scale_threshold; push_cast
    have : (2 : ℝ) * sc.n ≤ h_arg_11094 := le_trans (mul_le_mul_of_nonneg_right (by norm_num) form_nonneg_of_mem |>.trans_eq (mul_comm _ _))
      h_loc_1916
    linarith
  have h_loc_1940 : 0 ≤ h_arg_120 := FiniteLogSums_2.nonneg_of_sq_le_mul (by exact_mod_cast Fintype.card_pos) h_loc_14183
  have h_le_4607 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ pol_110 (by omega)).trans h_loc_14470
  have h_loc_5194 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) h_loc_18580.ne']
    have := hS.hT
    linarith
  have h_loc_2028 := RealLogarithm_2.differential_height_error_bound (K := ⌈C₁⌉₊) h_loc_23471 (h_loc_11380.trans (h_loc_6619.trans h_le_881)) hD0 h_loc_17854
    (le_trans (by norm_num) hC₁) (FiniteLogSums_2.le_pow_nat_ceil (le_trans (by norm_num) hΘ)) (Nat.cast_nonneg _) h_loc_16275
    (Nat.cast_nonneg _) hρ h_loc_1940 h_loc_15010 hΘ (h_loc_7810 _ (by omega)) h_le_4607 h_loc_5194
  have matrix_submodule_eq : (0 : ℝ) ≤ sc.T ^ 6 * Real.log (h * sc.T ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨st, -, h_loc_18341⟩ := hA (m := sc.n) (k₀ := k₀) (k₁ := integer_threshold η) (q := fun _ => 2 ^ (e'' + 4 * sc.n))
    (q₂ := fun _ => 2 ^ (e'' + 2 * sc.n)) (q₃ := fun _ => 2 ^ (e'' + sc.n)) (q'' := fun _ => 2 ^ e'')
    (Q := fun _ => FilteredSectionBounds) (K := root_certificate_at_admissible_scale (β := 1 / 20) h η h_loc_23096) (P' := root_enumeration_of_admissible_scale (β := 1 / 20) h η k₀)
    (P := root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (ScaleDominates := Real.sqrt sc.n)
    (s := (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1)
    (iterated_measure_bound (1 / 20) sc.n).toNNReal u.u h_loc_22471 (FiniteLogSums_2.linear_count_le_log_cube he (by omega) pol_110) h_loc_703
    (fun α => NumberFieldIntegration_1.affine_system_of_integer_scale hN.inv_sq_pos hN.initial_index_nonpos
      (ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.sequence_decay_bound hN (fun β => affine_relation_at_zero hN h_loc_11894 β) α))
    (fun α => admissible_measure_initial_bound hN.h_pos hN.inv_sq_pos hN.beta_condition hN.beta_le_one_twentieth hN.one_le_rank hN.initial_index_nonpos α)
    (fun α => NumberFieldIntegration_1.affine_system_of_integer_scale hN.inv_sq_pos hN.initial_index_nonpos (root_certificate_of_admissible_scale hN α)) h_le_5931
    (fun α j k => admissible_scale_root_certificate hN h_loc_11894 α j k) (fun α j k => admissible_measure_apply hN α j k)
    (h_loc_16275.trans ((pow_le_pow_right₀ h_le_5806 (by norm_num)).trans h_le_3823))
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n)))
    (FiniteLogSums_2.sqrt_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ sc.n))
      (h_loc_22708.trans (le_trans (le_mul_of_one_le_left h_le_3767 (by norm_num)) h_le_8218)))
    (fun α => (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueDistribution_4.profile_self_le hN.h_pos hN.inv_sq_pos (le_trans hS.step.error_le_inv_two_pow (by norm_num))
      le_rfl (root_certificate_of_admissible_scale hN α)).trans (Real.sq_sqrt form_nonneg_of_mem).ge)
    (FiniteLogSums_2.log_corrected_upper_le_time double_le_scaled_pow h_le_7647 (le_trans (by linarith) h_le_8218) h_le_3767)
    (fun _ => FiniteLogSums_2.sub_three_sq_bound (by linarith) h_le_8758 h_le_419 h_le_1350)
    (FiniteLogSums_2.mul_add_le_three_mul (Real.log_le_log (by exact_mod_cast h_arg_3603.pos) (h_loc_12004.trans (h_loc_2794.trans (h_arg_13534.trans h_le_6472))))
      (h_loc_6340 cS (by omega)) h_le_6454)
    (by
      have hb : ((isa_101 : ℝ) + 60) * Real.log sc.T ≤ 3 * Θ := by
        have := h_loc_6340 (isa_101 + 60) (by omega)
        push_cast at this
        linarith
      exact FiniteLogSums_2.add_le_sub_theta_sq h_loc_1238 hb h_le_8758 h_le_419 h_le_1350)
    (fun _ => FiniteLogSums_2.scaled_power_le_two_pow (h_loc_7910 4 (2 * sc.n) (by omega) (by omega)) rfl)
    (fun _ => FiniteLogSums_2.scaled_power_le_two_pow (h_loc_7910 4 (2 * sc.n) (by omega) (by omega)) (by omega))
    (fun _ => pow_dvd_pow 2 (by omega))
    (fun _ => FiniteLogSums_2.scaled_power_le_two_pow (h_loc_7910 isa_101 sc.n (by omega) le_rfl) (by omega))
    (fun _ => FiniteLogSums_2.log_prime_power_lower_bound h_arg_3603.pos h_arg_1924 (h_loc_6340 cS (by omega)) h_loc_13070 (by omega))
    (fun _ => FiniteLogSums_2.log_prime_power_lower_bound h_arg_3603.pos h_arg_1924 (h_loc_6340 cS (by omega)) h_loc_13070 le_rfl)
    (fun _ => hQq) (fun _ => ⟨h_loc_8283, h_loc_3196⟩) u.rat u.abv
    (fun X hX' => by
      have hcard : Real.log (Fintype.card (Box fun _ : AdmissibleScale Φ (1 / 20) sc.n => 2 ^ (e'' + 4 * sc.n))) ≤
          ((Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow,
          FiniteLogSums_2.log_nat_cast_two_pow]
        exact h_loc_9103
      have h_loc_18888 : (Θ ^ 2) ^ 6 ≤ sc.T := by rw [← pow_mul]; exact h_loc_7810 12 (by omega)
      have h_loc_3061 := FiniteLogSums_2.log_cost_le_power h_ne_zero_1249 h_le_5931 hs1 h_le_1065 pol_110 h_le_7647 hΘ
      have log_height_rat_cast_le_1 := invariant_family_error_bound h_loc_4634 (iterated_measure_bound (1 / 20) sc.n).toNNReal (h_le_5931.trans pol_110) hs1 (h_le_1065.trans (h_loc_7810 4 (by omega)))
        hcard h_loc_18888 (h_loc_3061.trans h_le_4798) ((le_add_of_nonneg_right matrix_submodule_eq).trans h_loc_2028) u.rat
      refine (family_size_le_radius_add_error log_height_rat_cast_le_1 X hX').trans ?_
      have h_le_1058 : o ≤ 1 := h_le_8337.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
      have h_loc_15072 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
      exact FiniteLogSums_2.radius_log_cost_bound le_rfl
        (add_le_add ((mul_le_mul_of_nonneg_left h_le_1058 (by positivity)).trans_eq (mul_one _)) h_loc_15072)
        h_ne_zero_1249 h_le_5931 hs1 h_le_1065 pol_110 h_le_7647 hΘ (h_loc_7810 28 (by omega)))
    u.upper u.mod h_loc_4634 hs1 (h_le_1065.trans (h_loc_7810 4 (by omega)))
    (by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow, FiniteLogSums_2.log_nat_cast_two_pow]
      linarith)
    (by linarith)
    (by linarith)
  have h_le_7972 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (le_trans hS.step.error_le_inv_two_pow (by norm_num))
  have hP : (160000 : ℝ) ≤ Θ ^ (h_arg_1103 + isa_101 + 8) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 3)) (pow_le_pow_right₀ h_le_5806 (by omega))
  obtain ⟨h_arg_12285, h_le_574, h_arg_9871, h_loc_24099⟩ := RealLogarithm_2.ultrascale_error_bounds pol_110 hN.inv_sq_pos (le_trans hS.step.error_le_inv_two_pow (by norm_num)) hP h_arg_13986
  have hM1 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) := by exact_mod_cast Fintype.card_pos
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_3078 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ≤ 100 * 100) (mul_le_mul_of_nonneg_left hΘ (by norm_num))) h_le_8218
  have h_loc_10537 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)) htT
  have hκ := RealLogarithm_2.lex_product_le (M := (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) : ℝ)) (S := sc.T ^ (1 / 1000 : ℝ))
    pol_110 (by positivity) (h_loc_16275.trans h_le_2145) exc_101 h_loc_10537 (by positivity) h_loc_24099
  have hne_106 : (0 : ℝ) ≤ ∑ α, profile_comparison sc.n (root_window_weight h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (root_window_weight h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) := by
    apply Finset.sum_nonneg
    intro α _
    unfold profile_comparison
    exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
      div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hG : ∑ α, profile_comparison sc.n (root_window_weight h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (root_window_weight h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) ≤
        (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) : ℝ) * Real.sqrt sc.n ^ 2 := by
    calc _ ≤ ∑ _α : AdmissibleScale Φ (1 / 20) sc.n, Real.sqrt sc.n ^ 2 := Finset.sum_le_sum fun α _ =>
          (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueDistribution_4.profile_self_le hN.h_pos hN.inv_sq_pos (le_trans hS.step.error_le_inv_two_pow (by norm_num))
            le_rfl (root_certificate_of_admissible_scale hN α)).trans (Real.sq_sqrt form_nonneg_of_mem).ge
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_6909 : (1 : ℝ) ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n))
  have h_le_1156 : Real.sqrt sc.n ≤ sc.n := FiniteLogSums_2.sqrt_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ sc.n)) le_rfl
  have h_lt_1240 : (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hce : (0 : ℝ) ≤ prime_power_residue_family_condition.rational_ultrascale_residue_scale sc := by unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_8506 : (0 : ℝ) ≤ int_to_lex_product ((Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := by
    unfold int_to_lex_product; exact Real.sqrt_nonneg _
  have hε : Real.sqrt (ultrascale_error_term sc (∑ α, profile_comparison sc.n (root_window_weight h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
        (root_window_weight h η (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)) (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n))
        (Real.sqrt sc.n) (δ + Real.sqrt η + 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) (8 * δ₁ + Real.sqrt η + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) sc.T⁻¹ 2
        (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card (AdmissibleScale Φ (1 / 20) sc.n)) ≤
      Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith), mul_comm _ (Fintype.card (AdmissibleScale Φ (1 / 20) sc.n) : ℝ)]
    unfold ultrascale_error_term
    refine (RealLogarithm_2.sqrt_sum_error_bound hM1 hne_106 hG h_le_6909 (by positivity) (by positivity) hce (by positivity)
      (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (RealLogarithm_2.product_estimate (Real.sqrt_nonneg _) h_le_1156 prime_bound_le h_le_1655 hN.inv_sq_pos.le
      h_arg_12285 h_le_574 h_arg_9871 hκ) (by linarith)
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold (1 / 20) sc.n := by
    exact_mod_cast (show 1 ≤ scale_threshold (1 / 20) sc.n by unfold scale_threshold; omega)
  obtain ⟨st', hst'⟩ := RationalBoxApproximation.mono
    (RealLogarithm_2.differential_height_scale_bound h_loc_11380 hD0 (le_trans (by norm_num) hC₁) hM1 h_le_5827 h_loc_1940 hΘ h_le_2145 h_le_4607 h_loc_5194)
    (hrange.trans (pow_le_pow_right₀ h_le_5806 (by norm_num : 13 ≤ 40)))
    (RealLogarithm_2.inverse_scale_error_absorption h_le_5931 pol_110 h_loc_3078) hε st
  refine ⟨st', ?_⟩
  rw [hst']
  exact residue_condition_mono (RealLogarithm_2.power_loss_le_quadratic_log_loss h_le_7647 hΘ) (by linarith) h_loc_18341

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

end
