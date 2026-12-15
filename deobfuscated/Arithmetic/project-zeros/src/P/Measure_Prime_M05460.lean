module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M73375
public import P.ExistsResidueRankSplitBound_M43851
public import P.AbsorbScaleError_M05241
public import P.FamilyBoundSmulOfLe_M27143
public import P.CombinedErrorLeInv_M00765
public import P.PrimeWeightTransfer_M64957
public import P.BallScaleLe_M13136
public import P.BallWeightLeOne_M70384
public import P.PowMulSuccLeExpCube_M04738
public import P.ChooseCoprimePrimePow_M99730
public import P.CardCarryLe_M81915
public import P.TenPowMulRpowNegLe_M62004
public import P.NonnegOfInvariantApproximation_M63565
public import P.FiniteBallConditionOfLe_M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.LocalOrder
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

set_option maxHeartbeats 800000 in
theorem order (hTS : SignedPairingIdentities.residue_class_measure_condition) (h_mem_412 : com_125.galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ A' c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      (sc.ω.hol_101 (Θ ^ (-(A' : ℝ))) fun P =>
        observable_family_close (Θ ^ (-(A' : ℝ))) (residue_field_value (w := w) sc.n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P)
          (fun E => ultrafilter_prime_weight sc.n ϖ (r - k) k g f P (residue_vector_transform k (r - k) E))) →
      sc.ω.hol_101 (Θ ^ (-(A : ℝ))) fun P =>
        observable_family_close (Θ ^ (-(A : ℝ))) (residue_field_value (w := w) sc.n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P)
          (ultrafilter_prime_weight sc.n ϖ r 0 g f P) := by
  obtain ⟨cS, analytic_condition_12⟩ := exists_residue_rank_split_bound
  obtain ⟨coordinate_transform, hSB⟩ := exists_rank_split_scale_bound
  obtain ⟨cH, h_arg_11290⟩ := exists_scale_exponent_1
  refine ⟨cS + coordinate_transform + cH, fun ce _ A => ?_⟩
  obtain ⟨relation_idempotent_presentation, K, -, blo_104⟩ := FiniteMeasureLowerBounds.modular_scale_estimate_1 h_mem_412 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + coordinate_transform + cH + relation_idempotent_presentation + 729 * (A + 5) + 1000000 * (K + 2) + 20 * ce + 10000 :=
    ⟨_, rfl⟩
  refine ⟨A + 5, c, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_loc_3961 h_loc_18083 h_loc_18456 h_loc_24771 hβ hη ϖ i₀ hK hϖ f hf ht h_loc_1195
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_2083).trans hG
  have mem_sup_multiples_iff : ∀ c' : ℕ, c' ≤ c → AdmissibleScale c' sc g sc.T := fun c' h => AdmissibleScale.finite_ball_condition_of_le hW pol_110 h
  have mG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' h => (pow_le_pow_right₀ h_mem_2083 h).trans hG
  have h_mem_1086 : ∀ c' : ℕ, c' ≤ c → sc.G ^ c' ≤ sc.ω.Λ := fun c' h => (pow_le_pow_right₀ continuous_matrix_eq h).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ c → Θ ^ c' ≤ sc.T := fun c' h => (pow_le_pow_right₀ h_le_5806 h).trans h_loc_18456
  have hRS : FiniteMeasureScaleBounds cS sc g := FiniteMeasureScaleBounds.mono (by omega) hR
  have h_loc_13832 : FiniteMeasureScaleBounds coordinate_transform sc g := FiniteMeasureScaleBounds.mono (by omega) hR
  have h_loc_1282 : FiniteMeasureScaleBounds cH sc g := FiniteMeasureScaleBounds.mono (by omega) hR
  have uniform_intermediate_valuation_condition_1 : r - k + k = r := Nat.sub_add_cancel hk
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using mΘ 1 (by omega)
  obtain ⟨q', q, Q', Q, q₀, _, _, _, _, _, h_le_1929, h_loc_18293, h_arg_14015, hQq, hQQ', hq₀, subadditive_iteration_bound_2, lq, h_arg_9459, h_loc_2072, h_arg_3360, ⟨J⟩, ⟨J₁⟩,
      ⟨CommutingMultiplicative⟩, ⟨J'⟩⟩ := blo_104 w sc g hR.1.2 (mem_sup_multiples_iff relation_idempotent_presentation (by omega)) (mG relation_idempotent_presentation (by omega)) hT he Θ r k h1 hk hrn h_loc_3961 h_loc_18083
    (mΘ relation_idempotent_presentation (by omega)) h_loc_24771 hβ f hf
  have h_loc_14572 : (K : ℝ) ≤ Θ ^ K := by
    calc (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Θ ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K * Θ := mul_nonneg (Nat.cast_nonneg K) h_le_3767.le
  obtain ⟨Z, h_arg_7554⟩ : ∃ Z : ℝ, Z = Θ ^ (K + 2) := ⟨_, rfl⟩
  have h_le_6422 : 2 * K * Θ ≤ Z := by
    have h2 : (2 : ℝ) * K ≤ Θ * Θ ^ K := mul_le_mul (by linarith) h_loc_14572 (Nat.cast_nonneg K) h_le_3767.le
    calc 2 * K * Θ ≤ Θ * Θ ^ K * Θ := mul_le_mul_of_nonneg_right h2 h_le_3767.le
      _ = Z := by rw [h_arg_7554]; ring
  have h_le_2349 : Θ ^ 2 ≤ Z := h_arg_7554 ▸ pow_le_pow_right₀ h_le_5806 (by omega)
  have h_le_1350 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_18083 h_le_3767.le
  have h_le_5451 : 100 ≤ Z := by linarith
  have h_lt_1105 : Z ^ 1000000 ≤ sc.T := by rw [h_arg_7554, ← pow_mul]; exact mΘ _ (by omega)
  have h_loc_6922 : Z ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ContainsSpecialLinear_1.le_real_power_of_pow_le (N := 1000) (by norm_num) (by linarith) pol_110
      (by rw [h_arg_7554, ← pow_mul]; exact mΘ _ (by omega)) (by norm_num)
  have h_loc_17006 : ∀ x : ℝ, x ≤ K * Θ → x ≤ Z := fun x hx => by linarith
  have h_loc_3603 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_2990 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_5127 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_linIndep_34 : (r : ℝ) ≤ Z := by linarith
  have h_loc_20398 : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hσ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hσ]; linarith
  have h_loc_12784 : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ Z := by rw [hσ]; linarith
  have hc' : ((10 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_le_5803 : sc.n * Real.log sc.Y ≤ Z := by linarith
  have h_le_8401 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := h_mem_1086 _ (by omega)
  have h_le_6510 : sc.G ^ 100 ≤ sc.ω.Λ := h_mem_1086 _ (by omega)
  obtain ⟨h_le_632, h_loc_12198, R, hR1, h_le_389⟩ := PrimeFiberMeasure.scale_le_prime_parameter hW (by omega) hG hK hϖ
  have h_loc_13194 := PrimeFiberMeasure.lt_prime_of_le_scale hW (by omega) (h_loc_3961.trans theta_pow_le_scale_1)
  let self_adjoint_lie_projection_sum : ∀ P : Nat.Primes, (characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F :=
    fun P E => if r < (P : ℕ) then ultrafilter_prime_weight sc.n ϖ (r - k) k g f P (residue_vector_transform k (r - k) E) else 0
  have hyS : ∀ P ∈ sc.ω.S, self_adjoint_lie_projection_sum P = fun E => ultrafilter_prime_weight sc.n ϖ (r - k) k g f P (residue_vector_transform k (r - k) E) := by
    intro P hP
    funext E
    simp only [self_adjoint_lie_projection_sum, if_pos (h_loc_13194 P hP)]
  have h_loc_8787 : ∀ P, Eqv (self_adjoint_lie_projection_sum P) := by
    intro P
    by_cases hP : r < (P : ℕ)
    · have hy : self_adjoint_lie_projection_sum P = fun E => ultrafilter_prime_weight sc.n ϖ (r - k) k g f P (residue_vector_transform k (r - k) E) := by
        funext E
        simp only [self_adjoint_lie_projection_sum, if_pos hP]
      rw [hy]
      exact PrimeMeasureBounds.prime_power_observable_equiv sc.n ϖ uniform_intermediate_valuation_condition_1 g hf P hP
    · have hy : self_adjoint_lie_projection_sum P = fun _ => 0 := by
        funext E
        simp only [self_adjoint_lie_projection_sum, if_neg hP]
      rw [hy]
      intro γ E _
      exact pri_109 γ
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]
      have := sc.linear_count_le_log_cube
      have : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
      linarith
    exact sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) he1)
  have h_le_4907 := sc.tau_pos
  have h_loc_23378 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)) h_arg_14015
  have h_le_7633 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := h_le_1929.trans (mul_le_mul_of_nonneg_left h_loc_23378 h_le_4907.le)
  have h_le_3516 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀ := by
    have h_loc_21966 : (Q' : ℝ) ≤ Q' * sc.T := le_mul_of_one_le_right (by positivity) pol_110
    have h_mem_2499 : sc.τ * Q' ≤ Q' := mul_le_of_le_one_left (by positivity) hτ1
    linarith
  have h_loc_24018 : 0 < sc.τ / sc.T := div_pos h_le_4907 adj_101
  have h_mem_2368 : sc.τ / sc.T ≤ sc.τ := div_le_self h_le_4907.le pol_110
  have height_ratio_le : ∀ x y : ℝ, x * sc.T ≤ sc.τ * y → x ≤ sc.τ / sc.T * y := fun x y h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    exact h
  have h_loc_1940 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  obtain ⟨h_arg_3505, h_arg_6289⟩ := complex_period_condition.PrimeConfiguration.prime_weight_transfer (Φ := Unit) (r := r) hT q₀ (10 * r) hc'
    (PrimeDensity_9.indexed_ball_family_bound k g hf) (PrimeDensity_9.indexed_ball_weight_le_one h1 hk g f) J' hnm h_le_3516
    (fun _ => h_le_5127)
  have h_loc_22090 : siegel_scale_estimate sc (sc.τ / sc.T) (Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))
      (residue_field_value (w := w) sc.n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f)))) (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6) :=
    PrimeFiberMeasure.siegel_scale_estimate_mono (PrimeFiberMeasure.siegel_scale_estimate_congr_uniform h_arg_3505 fun P E hE =>
      PrimeDensity_9.smul_marked_fiber_observable h1 hk g hf P hE) (by linarith)
  have sY := analytic_condition_12 w sc g hRS (mG cS (by omega)) hT (h_mem_1086 cS (by omega)) Θ r (r - k) k h1 uniform_intermediate_valuation_condition_1 hrn h_loc_3961 h_loc_18083
    (mΘ cS (by omega)) h_loc_24771 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_le_389 Q Q' hQQ' h_loc_2990 h_le_7633 J₁ CommutingMultiplicative
  have h_loc_613 := PrimeFiberMeasure.siegel_scale_estimate_congr_on sY hyS
  have residue_fiber_transform := h_arg_11290 w sc g h_loc_1282 (mG cH (by omega)) hT (h_mem_1086 cH (by omega)) Θ r r 0 h1 (by omega) hrn h_loc_3961 h_loc_18083
    (mΘ cH (by omega)) h_loc_24771 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_le_389 q q' h_loc_18293 h_loc_3603 h_le_1929 J
  obtain ⟨h_le_8337, h_loc_13249, h_arg_2060⟩ := PrimeFiberMeasure.inverse_scale_error_bounds_1 hT
  have h_loc_4970 := FiniteIndexData.cartier_image_condition_mono h_arg_6289 (pow_le_pow_right₀ continuous_matrix_eq (by norm_num : 4 ≤ 5))
    (pow_le_pow_right₀ continuous_matrix_eq (by norm_num : 30 ≤ 31)) h_arg_2060
  have card_root_scale := (invariant_pair_approximation_bound_2 hT hf h_loc_20398 J₁ CommutingMultiplicative (by linarith [hQQ']) h_loc_2990 h_le_7633 h_le_6510 h_le_632 h_loc_12198 hR1 h_le_389).1
  have packing_parameter_bound_1 := (compare_scaled_measures hT (m := r) (k := 0) (by rw [Nat.cast_zero, add_zero]; exact h_loc_20398)
    (PrimeDensity_9.ball_weight_sequence_bound_1 g hf) (PrimeDensity_9.ball_weight_le_one g f) J (by linarith [h_loc_18293]) h_loc_3603
    h_le_1929 h_le_6510 h_le_632 h_loc_12198 hR1 h_le_389).1
  have h_loc_24243 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := PrimeFiberMeasure.neg_mul_error_le_rpow_1 h_le_5806 (mΘ _ (by omega))
  obtain ⟨hvu, hu1⟩ := PrimeFiberMeasure.neg_rpow_add_five_le h_loc_18083 A
  have height_cons_one_le_sum : 0 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := by positivity
  have hD : sc.ω.hol_101 (1 / 4) fun P => observable_family_close (Θ ^ (-((A + 5 : ℕ) : ℝ)))
      (residue_field_value (w := w) sc.n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P) (self_adjoint_lie_projection_sum P) :=
    indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h_loc_1195 (by linarith) fun P hP h => by
      rw [hyS P hP]
      exact h
  have hUp := ContainsSpecialLinear_1.up (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => Q') hT he h_le_8401 h_le_5451 h_lt_1105 h_le_5803
    h_loc_24018 h_mem_2368 h_loc_12784 (fun _ => height_ratio_le _ _ (by linarith)) (fun _ => h_loc_17006 _ h_arg_9459) (fun _ => height_ratio_le _ _ hq₀)
    (fun _ => h_loc_17006 _ h_arg_3360) (by linarith) h_le_8337 h_loc_4970 card_root_scale
    (fun P => PrimeDensity_9.prime_residue_family_equiv g hf P) h_loc_8787 h_loc_22090 h_loc_613 hD
  have hSub := hSB w sc g h_loc_13832 (mG coordinate_transform (by omega)) hT (h_mem_1086 coordinate_transform (by omega)) Θ r (r - k) k h1 uniform_intermediate_valuation_condition_1 hrn h_loc_3961 h_loc_18083
    (mΘ coordinate_transform (by omega)) h_loc_24771 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_le_389 Q Q' q q' h_arg_14015 hQq hQQ' h_loc_18293 h_loc_2990 h_loc_3603 h_le_1929
    J₁ CommutingMultiplicative J
  have h_le_3895 := ResidueHaar.large_modulus_log_estimate hT hnm h_arg_14015 h_le_5127 J' (10 * r) hUp hSub
  have hsq : √((Fintype.card (Unit × Fin (r + 1)) : ℝ)) ≤ Z := by
    rw [hσ]
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hle : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      have hei_103 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hei_103 (by linarith)
        _ = ((r : ℝ) + 1) ^ 2 := (sq _).symm
    have hs : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hchain := PrimeFiberMeasure.nested_error_le_scale_error hT h_loc_6922 h_linIndep_34 (Real.sqrt_nonneg _) hsq
  have h_loc_21797 := FiniteIndexData.family_le_mono h_le_3895 (show _ ≤ 2 * Θ ^ (-((A + 5 : ℕ) : ℝ)) + 300 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 by linarith)
  have h_exists_127 := ContainsSpecialLinear_1.exists_prime_le_of_derivative_det_not_mem (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => q') hT he h_le_8401 h_le_5451 h_lt_1105
    h_le_5803 h_loc_24018 h_mem_2368 h_loc_12784 (fun _ => height_ratio_le _ _ (by linarith)) (fun _ => h_loc_17006 _ subadditive_iteration_bound_2)
    (fun _ => height_ratio_le _ _ ((mul_le_mul_of_nonneg_right h_loc_23378 adj_101.le).trans hq₀)) (fun _ => h_loc_17006 _ h_arg_3360) h_loc_21797 h_le_8337 h_loc_4970 packing_parameter_bound_1
    (fun P => PrimeDensity_9.prime_residue_family_equiv g hf P) (fun P => PrimeGrowthEstimates.ultrafilter_prime_weight_equiv sc.n ϖ r 0 g hf P) h_loc_22090 residue_fiber_transform
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h_exists_127 (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

end ExtendedRiemannHypothesis_1.Full_1.LocalOrder
