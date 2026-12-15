module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExistsJointMeasureScale_M54630
public import P.FamilyBoundSmulOfLe_M27143
public import P.CombinedErrorLeInv_M00765
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M73375
public import P.BallScaleLe_M13136
public import P.UltrascaleProfileEstimate_M07908
public import P.BallScaleIndependenceEq_M73284
public import P.SiegelUniformizationLift_M76480
public import P.IntervalIndexUnique_M04475
public import P.ModularScaleEstimate_M88010
public import P.NonnegOfInvariantApproximation_M63565
public import P.FiniteBallConditionOfLe_M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

set_option maxHeartbeats 800000 in
theorem admissible_residue_scale_bound (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ, 1 ≤ C ∧ ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.hol_101 (Θ ^ (-(A : ℝ))) fun P =>
        ∀ E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
          dist (ultrafilter_prime_weight (w := w) sc.n ϖ r 0 g f P E) (residue_field_value (w := w) sc.n (IsSaturated_1.WeightedColumnData r (ball_scale_bound_1 g f)) P E) ≤
            Θ ^ (-(A : ℝ)) := by
  obtain ⟨coordinate_field_const, h_loc_6280⟩ := exists_joint_measure_scale hTS h_mem_412
  obtain ⟨cS, h_loc_24376⟩ := exists_scale_exponent_1
  refine ⟨coordinate_field_const + cS, fun ce hce A => ?_⟩
  obtain ⟨val_166, h_loc_6147, h_le_8363⟩ := h_loc_6280 ce (by omega) (2 * A + 10)
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate h_mem_412 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = h_loc_6147 + cS + cF + (10000 + 20 * ce) + 2000000 + 1000 * (cF + 31) +
      729 * (2 * A + 10) := ⟨_, rfl⟩
  refine ⟨val_166 + 1, c, by omega, ?_⟩
  intro w sc g h_loc_2635 h_loc_16275 h_mem_1191 h_loc_22471 h_le_4697 he Θ r hr1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 h_arg_9368 hη ϖ i₀ hi₀ h_loc_8597 hϖ f pairing_neg_left hf
  rcases sc.ω.S.eq_empty_or_nonempty with hS | ⟨P₀, hP₀⟩
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall sc.ω (Q := fun _ => False) fun P hP => ?_)
      (Real.rpow_nonneg (by linarith) _) fun _ _ h => h.elim
    rw [hS] at hP
    exact absurd hP (Finset.notMem_empty P)
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : 0 < Θ := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have h_le_50 : (100 : ℝ) ≤ sc.G := sc.hundred_le_thirtieth_power.trans sc.cubic_splitting_bound
  obtain ⟨-, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_22088, h_le_6179, -, -, -, -⟩ := id h_loc_16275
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_loc_2926 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ pol_110 (by omega)).trans h_loc_22088
  have h_loc_10516 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.hundred_le_thirtieth_power adj_101.le
  have h_le_1196 : 100 ≤ g.β := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_7951 : 100 ≤ g.β * sc.T := h_le_1196.trans (le_mul_of_one_le_right h_ne_zero_1056.le pol_110)
  have h_le_2001 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101.le (by linarith)
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_le_8580 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_le_424 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_loc_8098 (by omega)).trans h_le_6179
  have h_le_7391 : g.β * sc.T ≤ sc.G :=
    (le_self_pow₀ h_loc_8098 (by omega : c ≠ 0)).trans h_mem_1191
  have h_le_4596 : Θ ≤ sc.T := (le_self_pow₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
  have h_loc_21171 : i₀ ≤ g.K := by omega
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have h_le_5467 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_21171) g.inv_sq_pos.le)) parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_le_2881 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right h_ne_zero_1056.le h_le_5400
  have h_le_5980 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_5467 h_ne_zero_1056.le
  have h_le_632 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_loc_12198 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have h_lt_46 : (0 : ℝ) < ϖ := by linarith
  have h_ne_zero_1094 : 0 < ϖ := by exact_mod_cast h_lt_46
  have h_lt_816 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) ∧ r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) ∧
      ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    have hw := sc.exists_computable_growth_exponent P hP
    have h4 : 4 * (ϖ : ℝ) < sc.lo := by rw [hϖ]; linarith
    have h_loc_14562 : (r : ℝ) < sc.lo := by linarith
    have h7 : (7 : ℝ) ≤ sc.lo := by linarith
    refine ⟨by exact_mod_cast h7.trans hw.1, by exact_mod_cast h_loc_14562.trans_le hw.1, by linarith [hw.1], hw.2⟩
  have h_lt_228 : (7 : ℝ) ≤ sc.Y := by
    have h := h_lt_816 P₀ hP₀
    have : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h.1
    linarith [h.2.2.2]
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith
  have h_loc_13118 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ h_le_6454
  have h_loc_2689 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_6454
  have h_loc_15650 : 0 ≤ sc.n * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) h_loc_2689
  have h_le_2364 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg h_loc_8098
  have h_lt_528 : sc.Y ^ sc.n ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_loc_13118)
  have h_loc_7584 : g.β * sc.T ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_loc_8098)
  have exc_100 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have scaled_root_bound : ∀ k m : ℕ, 0 < m → k * m ≤ c → Θ ^ k ≤ sc.T ^ (1 / (m : ℝ)) := fun k m hm global_bound_of_local_estimates_1 =>
    PrimeMeasure_10.pow_le_rpow_of_mul_le h_le_5806 theta_pow_le_scale_1 (by exact_mod_cast hm) (by exact_mod_cast global_bound_of_local_estimates_1)
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := scaled_root_bound 2 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_le_3742 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_le_3767.le
  have hcF : cF ≤ c := by omega
  have h_le_2293 : Real.log (sc.Y ^ sc.n) ≤ Θ := by rw [Real.log_pow]; exact h_loc_24771
  have h_loc_19866 : Θ ^ (cF + 31) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := scaled_root_bound (cF + 31) 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨q, q', tan_101, h_ne_zero_1227, h_loc_18293, h_loc_4191, h_le_7809, h_loc_5769, h_le_1929⟩ := PrimeMeasure_10.modular_scale_estimate_1 (r := r) (c := cF) h_loc_13118
    h_le_2293 h_le_7951 h_arg_9368 pol_110 h_le_2001 h_loc_3961 hΘ h_loc_19866 h_ne_zero_1056 rfl h_loc_2635.1.2
  haveI : NeZero q := ⟨tan_101.ne'⟩
  haveI : NeZero q' := ⟨h_ne_zero_1227.ne'⟩
  have h_le_846 : Real.log q ≤ sc.T := by
    have h_le_4030 : 0 ≤ Real.log q' := Real.log_nonneg (Nat.one_le_cast.2 h_ne_zero_1227)
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  set R : ℕ := ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊ with h_loc_13445
  have h_loc_5993 : (ϖ : ℝ) * sc.G ^ 2 ≤ R := Nat.le_ceil _
  have h_loc_19021 : (R : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R : ℝ) < (ϖ : ℝ) * sc.G ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_loc_12198 (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ continuous_matrix_eq
    have h4 : 100 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right h_le_50 (by linarith)
    have e1 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e2 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  obtain ⟨J⟩ := hF w sc g (AdmissibleScale.finite_ball_condition_of_le h_loc_16275 pol_110 hcF) ((pow_le_pow_right₀ h_loc_8098 hcF).trans h_mem_1191) he h_loc_2635.1.2
    (ball_weight_sequence g f) q (ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_weight_sequence_bound g f pairing_neg_left) (PrimeMeasure_10.ball_weight_sequence_is_bounded g f)
    (PrimeMeasure_10.ball_weight_le_one g f) h_loc_4191 h_le_846
  have h_mem_621 : cS ≤ c := by omega
  have h_loc_20222 := h_loc_24376 w sc g (FiniteMeasureScaleBounds.mono (by omega) h_loc_2635) ((pow_le_pow_right₀ h_loc_8098 h_mem_621).trans h_mem_1191) h_loc_22471
    ((pow_le_pow_right₀ continuous_matrix_eq h_mem_621).trans h_le_4697) Θ r r 0 hr1 (by simp) hrn h_loc_3961 hΘ ((pow_le_pow_right₀ h_le_5806 h_mem_621).trans theta_pow_le_scale_1)
    h_loc_24771 h_arg_9368 hη ϖ i₀ h_loc_8597 hϖ f pairing_neg_left hf R h_loc_5993 h_loc_19021 q q' h_loc_18293 h_le_7809 h_le_1929 J
  have h_le_6510 : sc.G ^ 100 ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_le_4697
  have uniform_intermediate_valuation_condition_1 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_loc_16921 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) :=
    le_trans (le_of_eq (by ring)) h_loc_18293
  have log_height_rat_cast_le_1 := (compare_scaled_measures (w := w) h_loc_22471 uniform_intermediate_valuation_condition_1 (ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_weight_sequence_bound g f pairing_neg_left)
    (PrimeMeasure_10.ball_weight_le_one g f) J h_loc_16921 h_le_7809 h_le_1929 h_le_6510 h_le_632 h_loc_12198 h_loc_5993 h_loc_19021).1
  have h_loc_2362 : 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact PrimeMeasure_10.ten_mul_neg_rpow_le h_loc_22471.1
  have hZT : (100 * Θ) ^ 1000000 ≤ sc.T := by
    calc (100 * Θ) ^ 1000000 ≤ (Θ ^ 2) ^ 1000000 := pow_le_pow_left₀ (by positivity) h_le_3742 _
      _ = Θ ^ 2000000 := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 (by omega)
      _ ≤ sc.T := theta_pow_le_scale_1
  have hτ' : 0 < sc.τ / sc.T := div_pos sc.tau_pos adj_101
  have h_mem_2368 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tau_pos.le pol_110
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ 100 * Θ := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_ne_zero_646 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    linarith
  have h_le_1610 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_le_4697
  have M2 := ContainsSpecialLinear_1.ultrascale_log_parameter_bound h_loc_22471 he h_le_1610 (by linarith : (100 : ℝ) ≤ 100 * Θ) hZT (by linarith) hτ' h_mem_2368 hcard
    (q := fun _ : Unit × Fin (r + 1) => q') (fun _ => h_ne_zero_646) (fun _ => by linarith) h_loc_2362 log_height_rat_cast_le_1
    (fun P => PrimeGrowthEstimates.ultrafilter_prime_weight_equiv sc.n ϖ r 0 g pairing_neg_left P) h_loc_20222
  have h_loc_21733 : h_loc_6147 ≤ c := by omega
  have h_loc_23200 : ⌈(val_166 : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg h_le_5806)) g.inv_sq_pos.le
    push_cast
    linarith
  have FreeGradedGenerators := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω (Finset.range (r + 1)) (fun _ => Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
    (fun k P => observable_family_close (Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
      (residue_field_value (w := w) sc.n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P) (ultrafilter_prime_weight sc.n ϖ r 0 g f P))
    (fun k hk => h_le_8363 w sc g (FiniteMeasureScaleBounds.mono (by omega) h_loc_2635) (AdmissibleScale.finite_ball_condition_of_le h_loc_16275 pol_110 h_loc_21733)
      ((pow_le_pow_right₀ h_loc_8098 h_loc_21733).trans h_mem_1191) h_loc_22471 ((pow_le_pow_right₀ continuous_matrix_eq h_loc_21733).trans h_le_4697) he Θ r k hr1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hrn h_loc_3961 hΘ ((pow_le_pow_right₀ h_le_5806 h_loc_21733).trans theta_pow_le_scale_1) h_loc_24771 h_arg_9368 hη
      ϖ i₀ h_loc_23200 h_loc_8597 hϖ f pairing_neg_left hf)
  set a : ℝ := Θ ^ A with h_arg_1638
  have ha : 1 ≤ a := one_le_pow₀ h_le_5806
  have h_loc_1478 : Θ ^ (2 * A + 10) = a ^ 2 * Θ ^ 10 := by rw [h_arg_1638]; ring
  have hA' : Θ ^ (-((2 * A + 10 : ℕ) : ℝ)) = (a ^ 2 * Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast, h_loc_1478]
  have hA : Θ ^ (-(A : ℝ)) = a⁻¹ := by rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast]
  have height_cons_one_le_sum : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have hlo_101 : ∀ j ≤ 6, prime_power_residue_family_condition.neg_mul_error_bound sc j ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by
    intro j hj
    have h1 := PrimeMeasure_10.iterated_third_rpow_le pol_110 hj
    have h2 : Θ ^ (2 * A + 10) ≤ sc.T ^ (1 / 729 : ℝ) := by
      have h := scaled_root_bound (2 * A + 10) 729 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    refine h1.trans ?_
    rw [Real.rpow_neg adj_101.le, ← h_loc_1478]
    exact inv_anti₀ (by positivity) h2
  have h5 := hlo_101 5 (by norm_num)
  have abv_100 := hlo_101 6 le_rfl
  have h_le_4474 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101.le _
  have h_le_2297 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
  have h_le_1373 : 62 * (a ^ 2 * Θ ^ 10)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have h2 : Θ ^ 10 ≤ a ^ 2 * Θ ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    norm_num at h1
    linarith
  rw [hA]
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω FreeGradedGenerators M2) ?_ fun P hP hQ E hE => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA']
    have := PrimeMeasure_10.rational_error_estimate_1 hΘ ha h_loc_3961 h_le_2297 abv_100
    push_cast
    linarith
  · obtain ⟨h7, h_loc_13194, h_mem_2555, h_loc_19448⟩ := h_lt_816 P hP
    have h_loc_19966 := PrimeMeasure_10.prime_interval_separation w.exists_int_of_linear_tests g f pairing_neg_left hf P (by linarith) h_mem_2555
    have prime_bound_le : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ + (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 4 * (10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) + prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
      linarith
    have h_le_7208 : (a ^ 2 * Θ ^ 10)⁻¹ + (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 4 * (10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) + prime_power_residue_family_condition.neg_mul_error_bound sc 6) ≤
        62 * (a ^ 2 * Θ ^ 10)⁻¹ := by linarith
    have hd := PrimeMeasure_10.supported_ball_measure_bound (w := w) hr1 sc.one_le_parameter h_ne_zero_1094 g f P h7 h_loc_13194 h_loc_19966 prime_bound_le (by linarith)
      (fun k hk => by
        intro E₁ E₂ h
        refine (hQ.1 k (Finset.mem_range.2 (by omega)) E₁ E₂ h).trans ?_
        rw [hA']
        linarith)
      (fun E hE => (hQ.2 E hE).trans (by linarith)) hE
    refine hd.trans ?_
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hL : ((r : ℝ) + 1) * sc.n * Real.log (P : ℕ) ≤ ((r : ℝ) + 1) * Θ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_loc_19448) (Nat.cast_nonneg _)) h_loc_24771
    exact PrimeMeasure_10.sqrt_perturbation_le_inv hΘ ha (Nat.cast_nonneg r) h_loc_3961 hL prime_bound_le h_le_7208

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
