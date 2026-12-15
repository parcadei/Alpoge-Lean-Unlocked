module
public import P.EqZeroOfGridVanishing_M91130
public import P.MemBallIntervalIff_M72078
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.AnalyticMatrixBoundsMono_M33598
public import P.ExistsScaledWeightsWithLogBound_M37621
public import P.InvariantFamilyExtension_M19419
public import P.InverseScaleErrorBounds_M05341
public import P.UniformWeightScaleEstimate_M27595
public import P.InvariantPairMidpointEstimate_M69813
public import P.SquareCornerBoundsOfResidueCell_M94480
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SqrtSumConstMulSqrtSq_M85740
public import P.ExistsModularScaleParameters_M68584
public import P.LeRpowInvOfPowLe_M36576

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Base

set_option maxHeartbeats 800000 in
theorem relation_coordinate_estimate (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : NormalizedWeightCoordinates κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      cartier_image_condition y R' D o → dist_le_of_observable_family_close y S Λ e →
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e₁) →
      ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 (Inv_100.smul 5 (square_corner_bounds_lift (1 / 5) (fun _ : NormalizedWeightCoordinates κ m => W) y)) (Inv_100.wei_100 fun α => (ζ α).toInv_100) (5 * e₁ + 5 * e + neg_mul_error_bound sc 9) := by
  obtain ⟨h_arg_12463, hC⟩ := WeightLogBounds.exists_modular_scale_parameters hH
  refine ⟨h_arg_12463, fun ce hce => ?_⟩
  obtain ⟨cS, c₁, hSup⟩ := hC ce hce
  refine ⟨cS + 30, c₁ + cS + 3000, fun C c h_loc_12429 hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hSt W _ h_loc_14161 h_le_1835 y R' D o U δ e₁ S Λ e h_arg_11553 h_arg_12039 h_arg_5638 h_arg_10699 _ho h_arg_12566 h_arg_13027
    h_arg_6146 h_le_3902 hΛ hS h_arg_5116 h_arg_9150 h_arg_7 orbit_height h_arg_304 hle ζ h_arg_14538
  classical
  have hT := hSt.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_7234 : 100 ≤ Θ := hSt.hundred_le_theta
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_loc_3391 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3) ^ 1000 ≤ sc.T := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hSt.finite_family_condition_35
    simpa using NonnegativeLog_1.le_rpow_inv_of_pow_le (pow_nonneg h_le_3767 3) adj_101.le (N := 1000) (by norm_num) h1
  set X := sc.T ^ (1 / 1000 : ℝ) with hX
  have h_loc_24386 : 0 ≤ X := Real.rpow_nonneg adj_101.le _
  have h_le_3707 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_5678 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_17688 : Θ ≤ X := by linarith
  have h_le_5366 : 100 ≤ X := by linarith
  have h_loc_732 : X * X ≤ sc.T := by
    rw [hX, ← Real.rpow_add adj_101]
    calc sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_7209 : X ≤ sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_le_5366 h_loc_24386
    linarith
  have theta_pow_le_scale_1 : Θ ≤ sc.T / 4 := by linarith
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hSt.exists_normal_closure_valuations.scale_pow_le_2
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h_le_3732)
    linarith [hSt.linear_relation]
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hε0 : 0 < ε := hSt.ε_pos
  have h_ne_zero_699 : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_loc_24187 : (0 : ℝ) < sc.T ^ 10 := pow_pos adj_101 10
  have h_loc_14066 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_ne_zero_699.le h_ne_zero_1243) h_loc_14161
  have h_le_1078 : Real.log W ≤ Θ := le_trans (Real.log_le_log h_ne_zero_699 h_loc_14066) hSt.period_index_le_exp
  have h_le_5386 : Real.log W ≤ sc.T / 4 := by linarith
  have hσ : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ X := by
    have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by simp [NormalizedWeightCoordinates]
    rw [hcard]
    have hm1 : (m : ℝ) + 1 ≤ Θ * Θ := by
      have := mul_le_mul_of_nonneg_right h_loc_7234 h_le_3767
      linarith [hSt.log_eq]
    have := mul_le_mul hSt.local_log_condition hm1 (by positivity) h_le_3767
    linarith
  have hs : Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ X := by
    calc Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) h_loc_24386
          linarith)
      _ = X := Real.sqrt_sq h_loc_24386
  have h_lt_382 : (1 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith [hSt.epsilon_le_one_div_hundred]
  have hM1 : (1 : ℝ) ≤ (16 / ε) ^ m * sc.T ^ cS := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_lt_382) (one_le_pow₀ pol_110)
  have first_period_eq : (0 : ℝ) ≤ (16 / ε) ^ m := pow_nonneg (by linarith) _
  have h_le_8185 : (16 / ε) ^ m * sc.T ^ cS ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) first_period_eq) h_le_1835
  have hsplit : sc.T ^ c = sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h_loc_8039 : sc.T ≤ sc.T ^ (c - cS - 10) := le_self_pow₀ pol_110 (by omega)
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have height_ratio_le : 2 * ((16 / ε) ^ m * sc.T ^ cS) ≤ (W : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ h_loc_24187]
    have hn : 0 ≤ (16 / ε) ^ m * sc.T ^ cS * sc.T ^ 10 :=
      mul_nonneg (mul_nonneg first_period_eq (pow_nonneg adj_101.le _)) h_loc_24187.le
    have := mul_le_mul_of_nonneg_left (le_trans polynomial_relation_iff h_loc_8039) hn
    calc 2 * ((16 / ε) ^ m * sc.T ^ cS) * sc.T ^ 10
        ≤ (16 / ε) ^ m * (sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10)) := by linarith
      _ = (16 / ε) ^ m * sc.T ^ c := by rw [hsplit]
      _ ≤ W := h_le_1835
  set W₁ := ⌊(W : ℝ) / sc.T ^ 10⌋₊ with hW₁
  have h_le_4481 : (16 / ε) ^ m * sc.T ^ cS ≤ W₁ := by
    have := Nat.sub_one_lt_floor ((W : ℝ) / sc.T ^ 10)
    linarith
  have h_lt_276 : 0 < W₁ := by
    have : (0 : ℝ) < W₁ := by linarith
    exact_mod_cast this
  have : NeZero W₁ := ⟨h_lt_276.ne'⟩
  have h_loc_14777 : (W₁ : ℝ) * sc.T ^ 10 ≤ W := by
    have := Nat.floor_le (div_nonneg h_ne_zero_699.le h_loc_24187.le)
    rwa [le_div_iff₀ h_loc_24187] at this
  have h_loc_3457 : (W₁ : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) h_loc_14777
  have h_le_1765 : Real.log W₁ ≤ sc.T / 4 := le_trans (Real.log_le_log (by exact_mod_cast h_lt_276) h_loc_3457) h_le_5386
  have h_loc_13713 : (W₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) h_loc_14777
  set lo : ℝ := ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T with hlo
  have h_ne_zero_896 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have h_le_2464 : lo ≤ (cS + 3) * Θ := by
    have h3 : (cS : ℝ) * Real.log sc.T ≤ cS * Θ := mul_le_mul_of_nonneg_left h_loc_3903 h_ne_zero_896
    have h1 := hSt.log_bound_trans
    have h2 := hSt.linear_estimate
    rw [hlo]
    linarith
  have h_le_5220 : (cS : ℝ) + 30 ≤ Θ := by
    have h1 := hSt.finite_weight_condition_5
    have h2 : ((cS + 30 : ℕ) : ℝ) ≤ C := by exact_mod_cast h_loc_12429
    push_cast at h2
    linarith
  have h_le_750 : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  obtain ⟨Q, h_lt_421, h_loc_8283, h_le_947⟩ :=
    NonnegativeLog_1.exists_nat_log_between (max (max lo (Real.log W + 10 * Real.log sc.T)) 0) (le_max_right _ _)
  have : NeZero Q := ⟨h_lt_421.ne'⟩
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast h_lt_421
  have h_le_7345 : lo ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_loc_8283
  have h_le_3910 : Real.log W + 10 * Real.log sc.T ≤ Real.log Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_loc_8283
  have h_le_3994 : (W : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [← Real.log_le_log_iff (mul_pos h_ne_zero_699 h_loc_24187) h_ne_zero_368, Real.log_mul h_ne_zero_699.ne' h_loc_24187.ne', Real.log_pow]
    push_cast
    linarith
  have h_le_7281 : 0 ≤ (cS : ℝ) * Θ := mul_nonneg h_ne_zero_896 h_le_3767
  have h_le_8536 : ((cS : ℝ) + 30) * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_5220 h_le_3767
  have hA : max (max lo (Real.log W + 10 * Real.log sc.T)) 0 ≤ (cS + 14) * Θ := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have h_loc_21966 : Real.log Q ≤ X := by linarith
  have h_le_3138 : Real.log Q ≤ sc.T / 4 := le_trans h_loc_21966 h_loc_7209
  have h_le_548 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  obtain ⟨Q₂, h_loc_4401, h_lt_1235, h_loc_23761⟩ :=
    NonnegativeLog_1.exists_nat_log_between (Real.log Q + 10 * Real.log sc.T) (add_nonneg h_le_548 (mul_nonneg (by norm_num) h_le_5037))
  have : NeZero Q₂ := ⟨h_loc_4401.ne'⟩
  have h_loc_5132 : (0 : ℝ) < Q₂ := by exact_mod_cast h_loc_4401
  have h_loc_20916 : (Q : ℝ) * sc.T ^ 10 ≤ Q₂ := by
    rw [← Real.log_le_log_iff (mul_pos h_ne_zero_368 h_loc_24187) h_loc_5132, Real.log_mul h_ne_zero_368.ne' h_loc_24187.ne', Real.log_pow]
    push_cast
    linarith
  have h_le_3885 : Real.log Q₂ ≤ X := by linarith
  have h_le_7813 : lo ≤ Real.log Q₂ := by linarith
  have h_le_8692 : Real.log Q₂ ≤ sc.T / 4 := le_trans h_le_3885 h_loc_7209
  have supp : ∀ (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → (∀ t, t ≤ 1 → f t ≤ 1) → ∀ (α : NormalizedWeightCoordinates κ m)
      (b : ℕ → ℝ → ℝ≥0), b = (fun j μ => f ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η j μ)) →
      (∀ (Q' : ℕ) [NeZero Q'], lo ≤ Real.log Q' → Real.log Q' ≤ sc.T / 4 → Nonempty (w.InvariantPairApproximation sc Q' b)) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ' : ResidueCellEstimate w sc q b, ResidueMomentBounds ζ' := by
    intro f eq_zero_of_rat_mul_integral hmono h_le_3549 α b hb
    subst hb
    have hP := hSup C c (by omega) B x w sc h η ε Θ m κ kl linear_approximation_filter N R hSt _
      (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteIndexing_1.affine_relation_system_map (NonnegativeLog_1.affine_relation_system_of_scale kl linear_approximation_filter m α.2) f eq_zero_of_rat_mul_integral hmono h_le_3549)
    rw [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteIndexing_1.concatenate_intervals_map _ f eq_zero_of_rat_mul_integral] at hP
    exact hP
  have h_loc_19965 : ∀ {a b : ℝ≥0}, a ≤ b → ∀ c : ℝ≥0, c * a ≤ c * b := fun h c => mul_le_mul_of_nonneg_left h zero_le
  have h_loc_2946 : (1 / 2 : ℝ≥0) * 1 ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h_loc_10166 : (1 / 2 : ℝ≥0) * (1 + 1) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h_le_8005 : (5 : ℝ≥0) * (1 / 5) ≤ 1 := le_of_eq (mul_one_div_cancel (by norm_num))
  have h_le_2910 : (1 / 2 : ℝ≥0) * (1 / 5 + 5 * (1 / 5)) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have coordinate_row_pairing := fun α : NormalizedWeightCoordinates κ m => supp (fun t => t) rfl monotone_id (fun t ht => ht) α
    ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η) rfl
  have h_loc_4635 := fun α : NormalizedWeightCoordinates κ m => supp (fun t => min t (1 / 5)) (by simp) (fun a b hab => min_le_min_right _ hab)
    (fun t ht => (min_le_left _ _).trans ht) α (fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5)) rfl
  have h_loc_17050 := fun α : NormalizedWeightCoordinates κ m => supp (fun t => t - 1 / 5) (by simp) (fun a b hab => tsub_le_tsub_right hab _)
    (fun t ht => tsub_le_self.trans ht) α (fun m' μ => (indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ - 1 / 5) rfl
  have h_loc_17670 := fun α : NormalizedWeightCoordinates κ m => supp (fun t => 1 / 2 * t) (by simp) (fun a b hab => h_loc_19965 hab _)
    (fun t ht => le_trans (h_loc_19965 ht _) h_loc_2946) α ((1 / 2 : ℝ≥0) • (indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η)
    (by funext j μ; rfl)
  have h_loc_8425 := fun α : NormalizedWeightCoordinates κ m => supp (fun t => 1 / 2 * (t + min t (1 / 5))) (by simp)
    (fun a b hab => h_loc_19965 (add_le_add hab (min_le_min_right _ hab)) _)
    (fun t ht => le_trans (h_loc_19965 (add_le_add ht ((min_le_left _ _).trans ht)) _) h_loc_10166) α
    ((1 / 2 : ℝ≥0) • ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η +
      fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5))) (by funext j μ; rfl)
  have h_loc_5589 := fun α : NormalizedWeightCoordinates κ m => supp (fun t => 1 / 2 * (t + (t - 1 / 5))) (by simp)
    (fun a b hab => h_loc_19965 (add_le_add hab (tsub_le_tsub_right hab _)) _)
    (fun t ht => le_trans (h_loc_19965 (add_le_add ht (tsub_le_self.trans ht)) _) h_loc_10166) α
    ((1 / 2 : ℝ≥0) • ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η +
      fun m' μ => (indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ - 1 / 5)) (by funext j μ; rfl)
  have det_102 := fun α : NormalizedWeightCoordinates κ m => supp (fun t => 5 * min t (1 / 5)) (by simp)
    (fun a b hab => h_loc_19965 (min_le_min_right _ hab) _)
    (fun t _ => le_trans (h_loc_19965 (min_le_right _ _) _) h_le_8005) α
    ((5 : ℝ≥0) • fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5)) (by funext j μ; rfl)
  have h_loc_2551 := fun α : NormalizedWeightCoordinates κ m => supp (fun t => 1 / 2 * (min t (1 / 5) + 5 * min t (1 / 5))) (by simp)
    (fun a b hab => h_loc_19965 (add_le_add (min_le_min_right _ hab)
      (h_loc_19965 (min_le_min_right _ hab) _)) _)
    (fun t _ => le_trans (h_loc_19965 (add_le_add (min_le_right _ _)
      (h_loc_19965 (min_le_right _ _) _)) _) h_le_2910) α
    ((1 / 2 : ℝ≥0) • ((fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5)) +
      (5 : ℝ≥0) • fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5))) (by funext j μ; rfl)
  choose h_loc_18295 h_loc_18158 using fun α : NormalizedWeightCoordinates κ m => (coordinate_row_pairing α).2 W h_le_8185 h_le_5386
  choose h_arg_13010 h_loc_3135 using fun α : NormalizedWeightCoordinates κ m => (h_loc_4635 α).2 W h_le_8185 h_le_5386
  choose h_arg_11793 h_loc_11328 using fun α : NormalizedWeightCoordinates κ m => (h_loc_17050 α).2 W₁ h_le_4481 h_le_1765
  choose h_arg_8863 h_arg_10171 using fun α : NormalizedWeightCoordinates κ m => (h_loc_17050 α).2 W h_le_8185 h_le_5386
  choose h_arg_10522 h_arg_5955 using fun α : NormalizedWeightCoordinates κ m => (h_loc_17670 α).2 W h_le_8185 h_le_5386
  choose h_arg_3883 h_arg_11413 using fun α : NormalizedWeightCoordinates κ m => (h_loc_8425 α).2 W h_le_8185 h_le_5386
  choose h_arg_11529 h_arg_12076 using fun α : NormalizedWeightCoordinates κ m => (h_loc_5589 α).2 W h_le_8185 h_le_5386
  choose h_arg_845 h_arg_13028 using fun α : NormalizedWeightCoordinates κ m => (h_loc_2551 α).2 W h_le_8185 h_le_5386
  choose h_arg_6002 h_arg_9668 using fun α : NormalizedWeightCoordinates κ m => (det_102 α).2 W h_le_8185 h_le_5386
  have h_ne_zero_1249 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h5 : ((1 / 5 : ℝ≥0) : ℝ) = 5⁻¹ := by norm_num
    rw [h5]
    exact inv_anti₀ (by norm_num) (by linarith [sc.hundred_le_thirtieth_power])
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h1 : Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (h_loc_18295 α).toInv_100) e₁ := hle h_loc_18295 h_loc_18158
  have h2 := prime_power_residue_family_condition.small_card_residue_bound (q' := fun _ : NormalizedWeightCoordinates κ m => W) (q₁' := fun _ : NormalizedWeightCoordinates κ m => W₁) (1 / 5) y
    (Inv_100.wei_100 fun α => (h_loc_18295 α).toInv_100) h1 orbit_height hT hσ (fun _ => h_loc_14161) (fun _ => h_loc_14777) (fun _ => h_loc_14777)
  have h3 := prime_power_residue_family_condition.uniform_weight_scale_estimate (q := fun _ : NormalizedWeightCoordinates κ m => W) (q' := fun _ : NormalizedWeightCoordinates κ m => W₁) (Q := fun _ : NormalizedWeightCoordinates κ m => Q)
    (a := fun α => (indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η) (θ := 1 / 5) h_ne_zero_1249 hθ hT hσ h_loc_18295 h_arg_13010 h_arg_11793 h_arg_8863 h_loc_18158 h_loc_3135 h_loc_11328 h_arg_10171
    h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076 (fun _ => h_loc_13713) (fun _ => h_le_3994) (fun _ => h_loc_21966)
    (fun α => ⟨(coordinate_row_pairing α).1 Q h_le_7345 h_le_3138, (h_loc_4635 α).1 Q h_le_7345 h_le_3138, (h_loc_17050 α).1 Q h_le_7345 h_le_3138⟩)
    (fun α => ⟨(h_loc_17670 α).1 Q h_le_7345 h_le_3138, (h_loc_8425 α).1 Q h_le_7345 h_le_3138, (h_loc_5589 α).1 Q h_le_7345 h_le_3138⟩)
    (fun _ => Q₂) (fun _ => h_loc_20916) (fun _ => h_le_3885) (fun α => (h_loc_4635 α).1 Q₂ h_le_7813 h_le_8692)
  have h4 := FiniteIndexData.le_of_square_corner_bounds h2 h3
  have h5 := FiniteIndexData.le_smul h4 5
  have abv_100 : SquareCornerBounds (Inv_100.smul 5 (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100)) (Inv_100.wei_100 fun α => (h_arg_6002 α).toInv_100)
      (Real.sqrt (∑ _α : NormalizedWeightCoordinates κ m, ((1 + ((5 : ℝ≥0) : ℝ)) * neg_mul_error_bound sc 2) ^ 2)) :=
    ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteIndexing_1.weighted_product_comparison 5 fun α =>
      prime_power_residue_family_condition.invariant_pair_midpoint_estimate 5 h_le_3994 h_loc_21966 hT ((h_loc_4635 α).1 Q h_le_7345 h_le_3138).some ((det_102 α).1 Q h_le_7345 h_le_3138).some
        ((h_loc_2551 α).1 Q h_le_7345 h_le_3138).some (h_arg_13028 α) (h_loc_3135 α) (h_arg_9668 α)
  have h7 := FiniteIndexData.le_of_square_corner_bounds h5 abv_100
  have h_loc_3336 : ∀ α : NormalizedWeightCoordinates κ m, (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η =
      (5 : ℝ≥0) • fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5) := by
    intro α
    funext j μ
    show RootEnumerationCertificate.concatenate_intervals _ h η j μ = 5 * min (RootEnumerationCertificate.concatenate_intervals _ h η j μ) (1 / 5)
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · rw [NonnegativeLog_1.five_mul_min_one_fifth, (scale_root_certificate_identity kl linear_approximation_filter hSt.m_pos hSt.steps_eq_ceil_log_two α.2 j _).2]
    · simp
  have key : ∀ (b : NormalizedWeightCoordinates κ m → ℕ → ℝ → ℝ≥0),
      (∀ α, b α = (5 : ℝ≥0) • fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5)) →
      ∀ h_arg_3418 : ∀ α, ResidueCellEstimate w sc W (b α),
      Le combine_residue_families_1 (Inv_100.smul 5 (square_corner_bounds_lift (1 / 5) (fun _ : NormalizedWeightCoordinates κ m => W) y)) (Inv_100.wei_100 fun α => (h_arg_3418 α).toInv_100)
        (5 * e₁ + 5 * e + neg_mul_error_bound sc 9) := by
    intro b hb h_arg_3418
    obtain rfl : b = fun α => (5 : ℝ≥0) • fun m' μ => min ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η m' μ) (1 / 5) :=
      funext hb
    have h_loc_9582 : SquareCornerBounds (Inv_100.wei_100 fun α => (h_arg_6002 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_3418 α).toInv_100)
        (Real.sqrt (∑ _α : NormalizedWeightCoordinates κ m, (2 / sc.T) ^ 2)) :=
      SquareCornerBounds.wei_100 fun α => prime_power_residue_family_condition.square_corner_bounds_of_residue_cell h_le_3994 h_loc_21966 ((det_102 α).1 Q h_le_7345 h_le_3138).some (h_arg_6002 α) (h_arg_3418 α)
    have h_loc_102 := FiniteIndexData.le_of_square_corner_bounds h7 h_loc_9582
    refine FiniteIndexData.family_le_mono h_loc_102 ?_
    have h_lt_179 : 0 ≤ neg_mul_error_bound sc 2 := Real.rpow_nonneg adj_101.le _
    rw [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteIndexing_1.sqrt_sum_const_mul_sqrt_sq (mul_nonneg (by positivity) h_lt_179),
      ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteIndexing_1.sqrt_sum_const_mul_sqrt_sq (div_nonneg (by norm_num) adj_101.le)]
    have hr := NonnegativeLog_1.scaled_lex_error_estimate pol_110 h_le_5366 (Real.sqrt_nonneg _) hs hΛ hS
    have h_loc_9234 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
    rw [h_loc_9234]
    unfold neg_mul_error_bound
    linarith
  exact key _ h_loc_3336 ζ

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights
