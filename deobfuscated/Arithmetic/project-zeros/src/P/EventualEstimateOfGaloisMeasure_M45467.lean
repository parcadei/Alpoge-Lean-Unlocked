module

public import P.WittCoordinateBound_M20223
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CardConfigurationSum_M54238
public import P.ExistsUniformPrimeThresholds_M88318
public import P.WeightedProductSumInlApply_M48249
public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.CombineResidueCoordinatesBijective_M84438

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

open ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteNorm_1

set_option maxHeartbeats 800000 in
theorem eventual_estimate_of_galois_measure (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → sc.n = n → UltrascaleParameterBounds c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → r < m → m ≤ n → NumberFieldApproximationData η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U →
    U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    measure_parameter_bounds w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ s : RationalBoxApproximation w sc h η (fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (extend_configuration_weights f α)) (fun _ : indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ => 2 ^ side)
        (weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E + h / N) (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5),
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun α => (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_configuration_weights f α)).concatenate_intervals h η) s.y (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (2 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  obtain ⟨h_arg_12463, h_arg_107⟩ := ScaledFiltrationCompatibility.ultrascale_power_bounds_imp_estimate hH
  refine ⟨max h_arg_12463 20, fun ce hce => ?_⟩
  obtain ⟨cS, h_mem_621⟩ := h_arg_107 ce (le_trans (le_max_left _ _) hce)
  clear h_arg_107
  have h_le_1902 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  refine ⟨max cS (3000 + 2000 * (30 + 20000 * (cS + 30))), fun c hc => ?_⟩
  have commute_adjoin_of_commute_pow : 3000 + 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (le_max_right _ _) hc
  have h_mem_895 : cS ≤ c := le_trans (le_max_left _ _) hc
  have h_le_8713 : 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (Nat.le_add_left _ _) commute_adjoin_of_commute_pow
  have h_le_6064 : 3000 ≤ c := le_trans (Nat.le_add_right _ _) commute_adjoin_of_commute_pow
  clear hc commute_adjoin_of_commute_pow
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ h_loc_24702 _hn h_loc_22189 h_arg_10248 hrm h_arg_237 h_arg_6696 hfm hN h_loc_17465
    he₀ h_le_8100 h_arg_4005 h_arg_6698 h_arg_11938 hD hρ hε0 h_arg_2702 h_arg_9648 h_arg_902 hδ dedekind_valuation double_le_scaled_pow h_lt_879
  obtain ⟨S, hA⟩ := h_lt_879
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_4601 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hΘ : (100 : ℝ) ≤ Θ := h_loc_22189.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_18456 : Θ ^ c ≤ sc.T := h_loc_22189.pow_le
  have theta_pow_le_scale_1 : Θ ≤ sc.T := (le_self_pow₀ h_le_5806 (ne_of_gt (lt_of_lt_of_le (by norm_num) h_le_6064))).trans h_loc_18456
  have h_le_2145 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (le_trans (by norm_num) h_le_6064)).trans h_loc_18456
  have h_loc_16402 : ∀ k : ℕ, k ≤ c → (100 : ℝ) ^ k ≤ sc.T := fun k hk =>
    ((pow_le_pow_left₀ (by norm_num) hΘ k).trans (pow_le_pow_right₀ h_le_5806 hk)).trans h_loc_18456
  have h_le_889 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (by norm_num) (h_loc_16402 5 (le_trans (by norm_num) h_le_6064))
  have h_loc_19907 : (2 : ℝ) ^ 20 ≤ sc.T := le_trans (by norm_num) (h_loc_16402 5 (le_trans (by norm_num) h_le_6064))
  have h_loc_434 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    have h5 := h_loc_16402 2500 (le_trans (by norm_num) h_le_6064)
    rwa [show (100 : ℝ) ^ 2500 = 10 ^ 5000 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]] at h5
  have hh : sc.T ^ 9 ≤ h := (pow_le_pow_right₀ pol_110 (le_trans (by norm_num) h_le_6064)).trans h_loc_24702.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hh
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_le_5806) hN
  have h_loc_6503 : (N : ℝ) ≤ sc.T := by
    refine h_loc_17465.trans ?_
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_15935 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  obtain ⟨hKu, h_le_5124⟩ := parameters_le_small_rpow (K := 30 + 20000 * (cS + 30)) hΘ h_loc_18456 h_le_8713 (le_trans (by norm_num) (Nat.le_add_right 30 _))
  clear h_le_8713
  have hK' : 30 + 20000 * ((cS : ℝ) + 30) ≤ sc.T ^ (1 / 2000 : ℝ) := by exact_mod_cast hKu
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 2000 : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hK' h_le_5124
  have hu1 : (1 : ℝ) ≤ u := h_le_5806.trans h_le_5124
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_3903 : Real.log sc.T ≤ 2000 * u := by
    have e : Real.log u = 1 / 2000 * Real.log sc.T := by rw [hu, Real.log_rpow adj_101]
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_loc_23 : 2 * u ^ 2 ≤ sc.T := by
    have e : u ^ 2000 = sc.T := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
      norm_num
    calc 2 * u ^ 2 ≤ u ^ 1998 * u ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ u by linarith).trans (le_self_pow₀ hu1 (by norm_num))
      _ = u ^ 2000 := by rw [← pow_add]
      _ = sc.T := e
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := h_loc_22189.log_growth_bound_1
  have hW : 3 * Θ + ((cS : ℝ) + 30) * Real.log sc.T ≤ U := by
    have h1 : ((cS : ℝ) + 30) * Real.log sc.T ≤ ((cS : ℝ) + 30) * (2000 * u) :=
      mul_le_mul_of_nonneg_left h_loc_3903 (by linarith)
    have h2 : u * (30 + 20000 * ((cS : ℝ) + 30)) ≤ u * u := mul_le_mul_of_nonneg_left hK' hu0.le
    rw [hu2] at dedekind_valuation
    linarith
  have hUT : U ≤ sc.T / 4 := by
    rw [hu2] at double_le_scaled_pow
    linarith
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    unfold prime_power_residue_family_condition.modular_divisibility_data_condition_1
    refine ⟨h_loc_434, ?_, ?_⟩
    · rw [hu2]
      linarith [h_loc_24771, h_le_5124, mul_le_mul_of_nonneg_left hu1 hu0.le]
    · rw [h_loc_24702.eval_fderiv_eq_sum]
      have e : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg adj_101.le]
        norm_cast
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 h_le_1902)
  clear h_loc_434
  have hSup := h_mem_621 c h_mem_895 B x w sc h η 0 0 0
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) h_loc_24702 h_loc_22471 h_loc_22189.coeff_gap_sub_one
    (by linarith [h_loc_22189.error_le_inv_two_pow]) le_rfl
    (by simp only [Int.cast_zero, sub_self, zero_mul, Real.exp_zero]; norm_num)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact pol_110)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact h_loc_24702.prime_estimate_identity)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero]; exact pol_110)
    (by simp only [sub_self, Int.cast_zero]; exact adj_101.le) (Nat.zero_le _) le_rfl le_rfl
  clear h_mem_621
  have house_zero_2 : ∀ b : Λ, indexed_root_certificate m f (split_index_equiv_prod hrm (Sum.inr b)) = fun _ _ => 0 := by
    intro b
    funext j k
    simp only [indexed_root_certificate, RootEnumerationCertificate.exists_refined_invariant_approximation, shifted_multiplicity, split_index_equiv_prod, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_zero]
    have h0 : f b k - m = 0 := Nat.sub_eq_zero_of_le (hfm b k)
    simp [h0]
  have h_loc_852 : ∀ b : Λ, (indexed_root_certificate m f (split_index_equiv_prod hrm (Sum.inr b))).AffineRelationSystem 0 0 0 := by
    intro b
    rw [house_zero_2 b]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ _ => rfl, fun _ _ h0 => absurd rfl h0⟩
  have hK := card_configuration_sum (Λ := Λ) hrm
  have h_le_4055 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h_loc_986 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_loc_4632 : (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ) : ℝ) = Fintype.card Λ * m := by
    rw [hK, Nat.cast_mul]
  have h_loc_12721 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ) ≤ 4 := by
    rw [h_loc_986, h_loc_4632, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have h_loc_9055 : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ)) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [h_loc_12721]⟩
  have h_loc_13738 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤
      2 * Real.sqrt (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), h_loc_986, h_loc_4632]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hM : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ Θ := h_loc_22189.names
  have h_le_2035 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ / 10 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      have := mul_le_mul_of_nonneg_left hΘ (show (0 : ℝ) ≤ Θ by linarith)
      linarith⟩
  have hlo_118 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ ^ 2 / 10 := by
    have h0 := Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)
    linarith [mul_nonneg (sub_nonneg.2 hρ) h0, mul_le_mul_of_nonneg_left h_le_2035 (show (0 : ℝ) ≤ Θ by linarith)]
  have hS0 : (0 : ℝ) < 10 ^ 9 * h * sc.T ^ 8 := by positivity
  have h_loc_20097 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ pol_110
  have h_le_7875 : 10 ^ 9 * h * sc.T ^ 8 ≤ (h * sc.T) ^ 9 := by
    have h1 : 10 ^ 9 * h * sc.T ^ 8 ≤ h * sc.T ^ 9 := by
      have : (0 : ℝ) ≤ h * sc.T ^ 8 := by positivity
      linarith [mul_nonneg this (sub_nonneg.2 h_le_889)]
    have h2 : h * sc.T ^ 9 ≤ h ^ 9 * sc.T ^ 9 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_3732 (by norm_num)) (by positivity)
    rw [mul_pow]
    linarith
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_loc_16643 : (1 : ℝ) ≤ h * sc.T ^ 8 := one_le_mul_of_one_le_of_one_le h_le_3732 h_loc_20097
  have h_loc_2028 : FiniteIndexData.SeparatedScaleBounds (10 ^ 9 * h * sc.T ^ 8) sc.T (1 / sc.T) := by
    refine ⟨by linarith, h_le_889, ?_, ?_, le_rfl, by rw [div_le_one adj_101]; exact pol_110, ⟨sc.ω, ?_⟩⟩
    · have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ pol_110 (by norm_num)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · calc (10 ^ 9 * h * sc.T ^ 8) ^ 140 ≤ ((h * sc.T) ^ 9) ^ 140 := pow_le_pow_left₀ hS0.le h_le_7875 140
        _ = (h * sc.T) ^ 1260 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 (le_trans (by norm_num) h_le_6064)
        _ ≤ sc.ω.Λ := h_loc_24702.bound_trans_eq
  have h_le_1368 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ sc.T := by
    have hlo_156 : Θ ^ 2 / 10 ≤ sc.T := (div_le_self (sq_nonneg Θ) (by norm_num)).trans h_le_2145
    exact hlo_118.trans hlo_156
  have h_loc_23297 : (weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E) ≤ h * sc.T := by
    by_cases h0 : (weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 0
    · linarith
    · push_neg at h0
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
  have h_le_3096 : (weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 := by
    have e : 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 = h * sc.T ^ 8 := by ring
    rw [e]
    have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ pol_110 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)]
  have h_loc_3226 : sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ h / N := by
    have hl : Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ 9 * Θ := by
      calc Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ Real.log ((h * sc.T) ^ 9) := Real.log_le_log hS0 h_le_7875
        _ = 9 * Real.log (h * sc.T) := by rw [Real.log_pow]; norm_num
        _ ≤ 9 * Θ := by linarith [h_loc_22189.hT]
    have h_loc_102 : 9 * Θ ≤ sc.T ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 100).trans sc.hundred_le_thirtieth_power) adj_101.le]
    have lie_103 : (0 : ℝ) < N := by linarith
    rw [le_div_iff₀ lie_103]
    calc sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) * N ≤ sc.T ^ 6 * (9 * Θ) * sc.T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) h_loc_6503 (by linarith)
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ sc.T ^ 6 * sc.T ^ 2 * sc.T := by gcongr
      _ = sc.T ^ 9 := by ring
      _ ≤ h := hh
  have tan_101 : ∀ b : Λ, indexed_exponent m (fun s => if s = 0 then e₀ else side) (split_index_equiv_prod hrm (Sum.inr b)) = 2 ^ e₀ := by
    intro b
    simp [indexed_exponent, split_index_equiv_prod]
  have h_loc_3603 : ∀ b : Λ,
      Real.log (indexed_exponent m (fun s => if s = 0 then e₀ else side) (split_index_equiv_prod hrm (Sum.inr b)) : ℝ) ≤ Θ := by
    intro b
    rw [tan_101 b]
    push_cast
    rw [Real.log_pow]
    have : (e₀ : ℝ) ≤ side := by exact_mod_cast he₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this h2]
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast h_loc_22189.measure_eq_of_bound
  have h_loc_7476 : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) +
      30 * Real.log sc.T ≤ U := by
    have hb : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 2 * Θ := by
      rcases le_total 0 (Real.log sc.Y) with hY | hY
      · linarith [mul_le_mul_of_nonneg_right hn2 hY]
      · linarith [mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (sc.n : ℝ) + 2 by linarith)]
    have : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        U - 30 * Real.log sc.T :=
      max_le (by linarith [mul_nonneg h_loc_15935 h_loc_4601]) (by linarith [mul_nonneg h_loc_15935 h_loc_4601])
    linarith
  have hQ : ∀ b : Λ, ∃ Q : ℕ, 0 < Q ∧
      (indexed_exponent m (fun s => if s = 0 then e₀ else side) (split_index_equiv_prod hrm (Sum.inr b)) : ℝ) * sc.T ^ 10 ≤ Q ∧
      max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        Real.log Q ∧ Real.log Q ≤ U := fun b =>
    ScaledFiltrationCompatibility.exists_modulus_log_interval (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) sc.hundred_le_thirtieth_power
      (by linarith [h_loc_3603 b, hW, mul_nonneg h_loc_15935 h_loc_4601]) h_loc_7476
  choose Q₀ h_ne_zero_368 hQq h_loc_8283 h_loc_3196 using hQ
  haveI : ∀ b, NeZero (Q₀ b) := fun b => ⟨(h_ne_zero_368 b).ne'⟩
  have J₀ : ∀ b : Λ, w.InvariantPairApproximation sc (Q₀ b) (indexed_count_weight h η m f (split_index_equiv_prod hrm (Sum.inr b))) := fun b =>
    ((hSup _ (h_loc_852 b)).1 (Q₀ b) ((le_max_right _ _).trans (h_loc_8283 b)) ((h_loc_3196 b).trans hUT)).some
  have hA' := prime_power_residue_family_condition.modulus_family_log_bounds (e := (split_index_equiv_prod hrm).symm) S.y hQq
    (fun b => ⟨(le_max_left _ _).trans (h_loc_8283 b), h_loc_3196 b⟩) J₀ hA
  rw [← ScaledFiltrationCompatibility.reindex_eq_inverse_action] at hA'
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101.le _
  have h_loc_22028 : prime_power_residue_family_condition.siegel_scale_bounds sc (fun i => indexed_count_weight h η m f (split_index_equiv_prod hrm (Sum.inl i))) (ScaledFiltrationCompatibility.reindexed_siegel_family (split_index_equiv_prod hrm) S.y)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (2 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro Q _ hQ' hQl J
    obtain ⟨hb, hd⟩ := hA' Q hQ' (fun α => ⟨(hQl α).1, (hQl α).2.trans (by linarith)⟩) J
    refine ⟨hb, fun A X h_le_5470 => (hd A X h_le_5470).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    linarith [mul_le_mul_of_nonneg_left h_loc_9055 hδ]
  have log_height_rat_cast_le_1 : FiniteIndexData.cartier_image_condition (ScaledFiltrationCompatibility.reindexed_siegel_family (split_index_equiv_prod hrm) S.y) (Θ ^ 2) ((weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (o + sc.T ^ (-(19 / 20 : ℝ))) := by
    have hp := cartier_image_push h_loc_2028 h_le_1368 h_le_3096 (cartier_image_reindex (ScaledFiltrationCompatibility.padic_condition_box_sum (split_index_equiv_prod hrm)) S.rat)
    refine cartier_image_condition_mono hp ?_ ?_ ?_
    · have : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2]
    · gcongr
    · have h2 := two_div_le_neg_rpow h_loc_19907
      rw [show o + 2 * (1 / sc.T) = o + 2 / sc.T by ring]
      exact add_le_add le_rfl h2
  have h_loc_19040 : FiniteIndexData.SquareCornerBounds (ScaledFiltrationCompatibility.reindexed_siegel_family (split_index_equiv_prod hrm) S.y) (Inv_100.wei_100 fun a => (S.ζ (split_index_equiv_prod hrm (Sum.inl a))).toInv_100)
      ((2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5) * Real.sqrt (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ))) := by
    have hn := SquareCornerBounds.push (SquareCornerBounds.exi_108 (ScaledFiltrationCompatibility.padic_condition_box_sum (split_index_equiv_prod hrm)) S.mab_100)
    intro X hX
    calc dist ((ScaledFiltrationCompatibility.reindexed_siegel_family (split_index_equiv_prod hrm) S.y).Y X)
          ((Inv_100.wei_100 fun a => (S.ζ (split_index_equiv_prod hrm (Sum.inl a))).toInv_100).Y X)
        = dist ((ScaledFiltrationCompatibility.reindexed_siegel_family (split_index_equiv_prod hrm) S.y).Y X)
          ((ScaledFiltrationCompatibility.reindexed_siegel_family (split_index_equiv_prod hrm) (Inv_100.wei_100 fun α => (S.ζ α).toInv_100)).Y X) := by
          rw [ScaledFiltrationCompatibility.weighted_product_sum_inl_apply (split_index_equiv_prod hrm) _ X hX]
      _ ≤ ε * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := hn X hX
      _ ≤ (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5) * Real.sqrt (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ)) := by
          have h1 := mul_le_mul_of_nonneg_left h_loc_13738 hε0
          have h2 := mul_nonneg hlo_101 (Real.sqrt_nonneg (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ) : ℝ))
          linarith
  let s' : RationalBoxApproximation w sc h η (fun a => indexed_root_certificate m f (split_index_equiv_prod hrm (Sum.inl a)))
      (fun a => indexed_exponent m (fun s => if s = 0 then e₀ else side) (split_index_equiv_prod hrm (Sum.inl a)))
      ((weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (Θ ^ 2) (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5) :=
    ⟨fun a => S.ζ (split_index_equiv_prod hrm (Sum.inl a)), fun a => S.good (split_index_equiv_prod hrm (Sum.inl a)),
      ScaledFiltrationCompatibility.reindexed_siegel_family (split_index_equiv_prod hrm) S.y, log_height_rat_cast_le_1, h_loc_19040⟩
  have hP : (fun a : indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ => indexed_root_certificate m f (split_index_equiv_prod hrm (Sum.inl a))) =
      fun α => RootEnumerationCertificate.exists_refined_invariant_approximation (extend_configuration_weights f α) := by
    funext a
    rcases a with k | i <;> rfl
  have hq : (fun a : indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ =>
      indexed_exponent m (fun s => if s = 0 then e₀ else side) (split_index_equiv_prod hrm (Sum.inl a))) = fun _ => 2 ^ side := by
    funext a
    rcases a with ⟨α, hk⟩ | ⟨α, h1, h2⟩
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [indexed_exponent, split_index_equiv_prod, h0]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [indexed_exponent, split_index_equiv_prod, h0]
  exact rational_box_approximation_congr hP hq s' h_loc_22028

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights
