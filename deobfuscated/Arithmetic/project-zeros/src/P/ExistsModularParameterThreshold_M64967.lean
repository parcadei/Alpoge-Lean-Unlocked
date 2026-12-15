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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Base

theorem exists_modular_parameter_threshold (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      cartier_image_condition (Inv_100.smul 5 (square_corner_bounds_lift (1 / 5) (fun _ : NormalizedWeightCoordinates κ m => W) y)) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨5, 300, fun C c hC hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hSt W _ h_loc_14161 h_cont_42 y R' D o U δ e₁ S Λ e h_le_2760 h_arg_10798 hD0 h_loc_10976 h_le_1001 prime_bound_le he₁ he0
    h_le_3902 hle_115 hST dedekind_valuation double_le_scaled_pow hy hMod h_loc_20990 h_loc_16413
  have hs := hSt.exists_normal_closure_valuations
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_lt_328 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_5806 hk).trans hSt.finite_family_condition_35
  have h_mem_894 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ pol_110 hk).trans hs.scale_pow_le_2
  have h_le_1820 : Θ ^ 10 ≤ sc.T := h_lt_328 10 (by omega)
  have h_le_1057 : sc.T ^ 7 ≤ h := h_mem_894 7 (by omega)
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) h_le_1057
  have h_le_1161 : 0 < h := by linarith
  have h_le_1350 : (10000 : ℝ) ≤ Θ ^ 2 := by
    have := mul_le_mul hΘ hΘ (by norm_num) h_le_3767; linarith
  have h_le_8536 : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hΘ h_le_3767; linarith
  have h_loc_16402 : (10000000000 : ℝ) ≤ sc.T := by
    have a : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have b := h_lt_328 5 (by omega)
    norm_num at a
    linarith
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_loc_18580 (le_mul_of_one_le_left h_loc_18580.le h_le_3732)
    linarith [hSt.linear_relation]
  have h_le_2016 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    have : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
    linarith [hSt.linear_relation]
  have h_le_2145 : 2 * Θ ≤ sc.T := by
    have := h_lt_328 2 (by omega)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have polynomial_condition_6 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne W)
  have h_le_2168 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_le_750 : 0 ≤ Real.log W := Real.log_nonneg polynomial_condition_6
  have h_loc_10655 : (W : ℝ) ≤ N := by
    have a : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have b := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ W)
    linarith
  have h_le_1078 : Real.log W ≤ Θ := (Real.log_le_log (by linarith) h_loc_10655).trans hSt.period_index_le_exp
  have h_loc_15266 : sc.T ≤ W := by
    have h_lt_382 : (1 : ℝ) ≤ (16 / ε) ^ m :=
      one_le_pow₀ (by rw [le_div_iff₀ hSt.ε_pos]; linarith [hSt.epsilon_le_one_div_hundred])
    have a : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
    have b := mul_le_mul_of_nonneg_right h_lt_382 (pow_nonneg h_loc_18580.le c)
    linarith
  have h_le_5708 : 1 ≤ Real.log W := by
    have he : Real.exp 1 ≤ W := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by simp [NormalizedWeightCoordinates]
  have h_le_1469 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by
      rw [hSt.kappa_eq_ceil_inv_sq]
      exact Nat.ceil_pos.mpr (by have := hSt.ε_pos; positivity)
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt ((Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (Real.log N + Real.log W)) :=
    ⟨_, rfl⟩
  have h_loc_1065 : σ ^ 2 = (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * (Real.log N + Real.log W) := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have h_le_6533 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ1 : 1 ≤ σ := by
    have hk : (1 : ℝ) ≤ κ * (m + 1) := by
      have := mul_le_mul h_le_1469 (by linarith : (1 : ℝ) ≤ m + 1) zero_le_one (by linarith); linarith
    have hsum : (1 : ℝ) ≤ Real.log N + Real.log W := by linarith
    have : 1 ≤ σ ^ 2 := by
      rw [h_loc_1065, hM]
      have := mul_le_mul hk hsum zero_le_one (by linarith)
      linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self h_le_6533 hlt
    linarith
  have h_loc_18126 : σ ≤ Θ ^ 2 := by
    have a1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hSt.local_log_condition (by linarith [hSt.log_eq]) (by positivity) h_le_3767
    have a2 : Real.log N + Real.log W ≤ 2 * Θ := by linarith [hSt.period_index_le_exp]
    have a3 : (κ : ℝ) * (m + 1) * (Real.log N + Real.log W) ≤ Θ * (Θ + 1) * (2 * Θ) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    have le_one_sub_inv_mul : 0 ≤ Θ ^ 2 * (Θ ^ 2 - 2 * Θ - 2) := mul_nonneg (by positivity) (by linarith)
    have : σ ^ 2 ≤ (Θ ^ 2) ^ 2 := by rw [h_loc_1065, hM]; linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (by positivity) hlt
    linarith
  have h_loc_23734 : σ ≤ sc.T := h_loc_18126.trans (h_lt_328 2 (by omega))
  have h_loc_20275 : Real.log ((∏ _α : NormalizedWeightCoordinates κ m, (N : ℝ)) * ∏ _α : NormalizedWeightCoordinates κ m, (W : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (pow_ne_zero _ (ne_of_gt (by linarith))) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow, Real.log_pow, h_loc_1065]
    exact le_of_eq (by ring)
  have h_lt_325 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 pol_110)
  have hL : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have : Real.log (σ * sc.T) ≤ Real.log (sc.T ^ 2) :=
      Real.log_le_log (mul_pos (by linarith) h_loc_18580) (by rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_23734 h_loc_18580.le)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hA : 220 * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ 661 * Θ ^ 3 := by
    have h1 : σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 2 * (1 + 2 * Θ) :=
      mul_le_mul h_loc_18126 (by linarith) (by linarith) (by positivity)
    have t2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hΘ (sq_nonneg Θ); linarith
    linarith
  have valuation_of_lie_reduction_1 : 3306 * Θ ^ 3 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right h_le_1350 (pow_nonneg h_le_3767 3)
    have := pow_nonneg h_le_3767 3
    linarith
  have h_loc_3391 : 1 ≤ Θ ^ 3 := one_le_pow₀ h_le_5806
  have hsq : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
    rw [← Real.rpow_add h_loc_18580]; norm_num
  have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_loc_18580.le _
  have h_le_5896 : 10 ≤ sc.T ^ (1 / 2 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hss : 10 * sc.T ^ (1 / 2 : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_right h_le_5896 hs0; linarith
  have h_le_1837 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : Θ ^ 5 * Θ ^ 5 ≤ sc.T := by linarith [h_le_1820]
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have polynomial_relation_iff : (100 : ℝ) ≤ sc.T ^ 2 := by
    have := mul_le_mul pol_110 h_loc_22210 (by norm_num) h_loc_18580.le; linarith
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right pol_110 h_loc_18580.le; linarith
  have h_le_3182 : sc.T ^ 2 ≤ h * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_3732 (sq_nonneg sc.T); linarith
  have hr : SeparatedScaleBounds (h * sc.T ^ 2) sc.T sc.T⁻¹ := by
    refine ⟨?_, by linarith, ?_, ?_, le_of_eq (one_div _), inv_le_one_of_one_le₀ pol_110, ⟨sc.ω, ?_⟩⟩
    · linarith
    · linarith
    · have abv_100 : sc.T ^ 6 ≤ h := h_mem_894 6 (by omega)
      have : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right abv_100 (by positivity)
    · have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
      have h_loc_12741 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_le_1161.le h_le_3732) (sq_nonneg sc.T); linarith
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (by positivity) h_loc_12741 140
        _ = (h * sc.T) ^ 280 := by ring
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_16353 (by omega)
        _ ≤ sc.ω.Λ := hs.bound_trans_eq
  have h_le_5646 : 0 ≤ h * sc.T := by positivity
  have a1 : h * sc.T * 10000000000 ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_left h_loc_16402 h_le_5646
  have a2 : sc.T ^ 8 ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_right h_le_1057 h_loc_18580.le; linarith
  have a3 : 100 * sc.T ^ 7 ≤ sc.T ^ 8 := by
    have := mul_le_mul_of_nonneg_right h_loc_22210 (pow_nonneg h_loc_18580.le 7); linarith
  have hP : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h_le_2016.trans h_le_2145) (pow_nonneg h_loc_18580.le 6); linarith
  have h_le_5413 : sc.T ^ 8 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_3096 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD1 : D + 10 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_le_3506 : 0 ≤ sc.T ^ 7 := pow_nonneg h_loc_18580.le 7
  have h_le_3684 : (53 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
    have b : (53 : ℝ) ^ 50 ≤ sc.T := by
      have a : (53 : ℝ) ^ 50 ≤ Θ ^ 50 := pow_le_pow_left₀ (by norm_num) (by linarith) 50
      linarith [h_lt_328 50 (by omega)]
    calc (53 : ℝ) = ((53 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
  have h_le_2797 : 53 * sc.T⁻¹ ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
    have hsplit : sc.T ^ (-(49 / 50 : ℝ)) = sc.T⁻¹ * sc.T ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h_loc_18580]; norm_num
    rw [hsplit]
    have : 0 < sc.T⁻¹ := inv_pos.mpr h_loc_18580
    have := mul_le_mul_of_nonneg_left h_le_3684 this.le
    linarith
  have h_loc_21124 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pol_110
  have h_le_5220 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ h_le_5806 hC
  have h_loc_14013 : R' ≤ sc.T := by linarith
  have hR1 : R' + 100 * (((1 / 5 : ℝ≥0) : ℝ) + 2) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ sc.T := by
    push_cast; linarith
  have h_loc_14297 := product_modulus_family_bound (q := fun _ : NormalizedWeightCoordinates κ m => N) (y := y) hr (1 / 5)
    (by exact_mod_cast (by linarith : (1 / 5 : ℝ) ≤ sc.T)) (fun _ : NormalizedWeightCoordinates κ m => W) hσ1 h_loc_23734 h_loc_20275 h_loc_14013 hR1 h_le_3096 hy
  have eval2_smul_of_is_homogeneous := cartier_image_smul hr 5 (by exact_mod_cast (by linarith : (5 : ℝ) ≤ sc.T)) hR1 hD1 h_loc_14297
  refine cartier_image_condition_mono eval2_smul_of_is_homogeneous ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights
