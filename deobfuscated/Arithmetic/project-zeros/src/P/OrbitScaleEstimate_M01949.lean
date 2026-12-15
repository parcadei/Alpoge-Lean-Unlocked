module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M83958
public import P.ConcatenateIntervalsSmul_M00426
public import P.FiniteFamilyScaleEstimate_M73062
public import P.SqrtSumConstMulSqrtSq_M85740
public import P.InverseScaleErrorBounds_M05341
public import P.UniformWeightScaleEstimate_M27595
public import P.InvariantPairMidpointEstimate_M69813
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EventuallyExpNegLeRpow_M76403

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

set_option maxHeartbeats 800000 in
theorem orbit_scale_estimate (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2))
      (fun α => root_enumeration_1 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    ∀ ζ₁ : ∀ α : σ₀ × Fin (r + 1), ResidueCellEstimate w sc q₁ ((root_enumeration_certificate_at_scale_1 r η k₀ α.2).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α)) →
      Le combine_residue_families_1 (box_siegel_family q₁ Y.y) (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100)
        ((C * δ₁ + C * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_arg_3977, h_loc_8932⟩ := FiniteAverage_1.finite_family_scale_estimate hH
  refine ⟨h_arg_3977, 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := h_loc_8932 ce hce
  refine ⟨c₁ + 2500, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y h_arg_11771 h_arg_928
  obtain ⟨hT, hcell⟩ := hc₁ c (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have h_loc_7234 : (100 : ℝ) ≤ Θ := H.step.ge
  have ten_101 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) H.step.pow_le
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) ten_101
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact ten_101
  have h_le_2948 : Θ ^ 20 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101 (by norm_num),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact ten_101
  have theta_pow_le_scale_1 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by nlinarith) key
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names theta_pow_le_scale_1
  have tan_101 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_1000 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_loc_4636 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_1000.le (one_le_pow₀ pol_110)) H.family_eq
  have h_loc_3603 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.measure_eq_1 theta_pow_le_scale_1
  have h_le_3206 : Real.log q₁ ≤ Θ := le_trans (Real.log_le_log h_ne_zero_1000 h_loc_4636) H.measure_eq_1
  have h_loc_11792 : (q₁ : ℝ) ≤ q₁ * sc.T ^ 11 := le_mul_of_one_le_right h_ne_zero_1000.le (one_le_pow₀ pol_110)
  have h_loc_11749 : (q₁ : ℝ) ≤ q * sc.T ^ 11 := le_trans h_loc_4636 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ pol_110))
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) H.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_3903 : Real.log sc.T ≤ Θ :=
    le_trans (Real.log_le_log h_loc_18580 (le_mul_of_one_le_left adj_101 h_le_3732)) H.step.hT
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.sum_fiber_eq_sum_sigma
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have h_loc_19448 := (sc.exists_computable_growth_exponent P hP).2
    linarith
  have h_le_2363 : sc.T ^ 20 ≤ (q₁ : ℝ) := by
    have a1 : sc.T ^ 20 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
    have a2 : sc.T ^ c ≤ (h * sc.T) ^ c := pow_le_pow_left₀ adj_101 (le_mul_of_one_le_left adj_101 h_le_3732) c
    have a3 : (h * sc.T) ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
      le_mul_of_one_le_left (pow_nonneg (mul_nonneg (by linarith) adj_101) _) (one_le_pow₀ hY)
    linarith [H.scale_product_le_first_modulus]
  have h_loc_17465 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one adj_101; linarith
  have h_loc_13540 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by linarith
  have h_le_1119 : 0 < ⌈sc.T⌉₊ ^ 10 := pow_pos (Nat.cast_pos.mp h_loc_13540) 10
  have h_loc_11155 : (2048 : ℝ) ≤ sc.T := le_trans (by nlinarith) (le_trans (pow_le_pow_right₀ h_le_5806 (by norm_num : 2 ≤ 2000)) ten_101)
  have h_loc_21562 : ⌈sc.T⌉₊ ^ 10 ≤ q₁ := by
    have : ((⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ q₁ := by
      push_cast
      calc (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_loc_13540.le hN2 10
        _ = 1024 * sc.T ^ 10 := by ring
        _ ≤ sc.T ^ 10 * sc.T ^ 10 := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_22210 10)
        _ = sc.T ^ 20 := by ring
        _ ≤ q₁ := h_le_2363
    exact_mod_cast this
  have h_ne_zero_835 : 1 ≤ q₁ / ⌈sc.T⌉₊ ^ 10 := Nat.div_pos h_loc_21562 h_le_1119
  haveI : NeZero (q₁ / ⌈sc.T⌉₊ ^ 10) := ⟨by omega⟩
  have h_loc_17508 : (1 : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_ne_zero_835
  have h_loc_21736 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ q₁ := by
    have hm : q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 ≤ q₁ := Nat.div_mul_le_self q₁ _
    calc ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by
          gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q₁ := by exact_mod_cast hm
  have h2' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    have hlt := Nat.lt_div_mul_add (a := q₁) h_le_1119
    have hlt' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 + (⌈sc.T⌉₊ : ℝ) ^ 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt.le
      push_cast at this
      exact this
    have h_le_2625 : (0 : ℝ) ≤ (⌈sc.T⌉₊ : ℝ) ^ 10 := by positivity
    have h_loc_7599 : (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_loc_13540.le hN2 10
    have h_ne_zero_1243 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc (q₁ : ℝ) ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by nlinarith
      _ ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2 * sc.T) ^ 10 := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2048 * sc.T ^ 10) := by ring
      _ ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (sc.T * sc.T ^ 10) := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by ring
  have h_loc_24669 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 4 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)) h_loc_21736
  have h_loc_1378 : Real.log ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ pol_110)) h_loc_21736))
      h_le_3206
  haveI : NeZero (q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne q) h_le_1119.ne'⟩
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
  have h_loc_20140 : Real.log ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_5243 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 1 + Θ := by
      calc Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log (2 * sc.T) := Real.log_le_log h_loc_13540 hN2
        _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Θ := add_le_add (le_trans Real.log_two_lt_d9.le (by norm_num)) h_loc_3903
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := H.measure_eq_1
    push_cast
    nlinarith
  have h_loc_20636 : (q₁ : ℝ) ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    refine le_trans h_loc_11749 ?_
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_right q h_le_1119
  set q₁' := q₁ / ⌈sc.T⌉₊ ^ 10 with h_arg_7287
  set Q₂ := q * ⌈sc.T⌉₊ ^ 10 with h_arg_1911
  have h_loc_2816 : ∀ i : ℕ, (root_enumeration_1 r η k₀ i).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉ :=
    fun i => FiniteIndexing_1.root_enumeration_affine r H.one_le_rank H.inv_sq_pos H.initial_index_nonpos i
  have mem_top_of_lead_ne_zero : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
      ∃ ζ : ResidueCellEstimate w sc Q (fun j μ => f ((root_enumeration_1 r η k₀ i).concatenate_intervals h η j μ)), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro i f eq_zero_of_rat_mul_integral hfm hf1 Q _ hQ h_le_4437
    have := (hcell _ (FiniteIndexing_1.affine_relation_system_map (h_loc_2816 i) f eq_zero_of_rat_mul_integral hfm fun x hx => le_trans (hfm hx) hf1)).1 Q hQ h_le_4437
    rwa [FiniteIndexing_1.concatenate_intervals_map _ f eq_zero_of_rat_mul_integral] at this
  have h_loc_21240 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.InvariantPairApproximation sc Q (fun j μ => f ((root_enumeration_1 r η k₀ i).concatenate_intervals h η j μ))) := by
    intro i f eq_zero_of_rat_mul_integral hfm hf1 Q _ hQ h_le_4437
    have := (hcell _ (FiniteIndexing_1.affine_relation_system_map (h_loc_2816 i) f eq_zero_of_rat_mul_integral hfm fun x hx => le_trans (hfm hx) hf1)).2 Q hQ h_le_4437
    rwa [FiniteIndexing_1.concatenate_intervals_map _ f eq_zero_of_rat_mul_integral] at this
  have nn : ∀ {a b : ℝ≥0}, (a : ℝ) ≤ b → a ≤ b := fun h => NNReal.coe_le_coe.mp h
  have mem_prime_ideal_iff_dvd : Monotone fun x : ℝ≥0 => x := monotone_id
  have image_mem_of_dual_frames : Monotone fun x : ℝ≥0 => 1 / 2 * x := fun a b hab => by dsimp only; gcongr
  have mM : Monotone fun x : ℝ≥0 => min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have power_series_ideal_1 : Monotone fun x : ℝ≥0 => 1 / 2 * x - 1 / 10 := fun a b hab => by dsimp only; gcongr
  have h_mono_12 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have kappa10_1 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_mono_2 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + (1 / 2 * x - 1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_mono : Monotone fun x : ℝ≥0 => 1 / 2 * (x + 1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have h_iff_61 : Monotone fun x : ℝ≥0 => 10 * min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have h_mono_9 : Monotone fun x : ℝ≥0 => 1 / 2 * (min (1 / 2 * x) (1 / 10) + 10 * min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have extend_rational_matrix_algebra : (1 / 2 * 1 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have bM : min (1 / 2 * 1 : ℝ≥0) (1 / 10) ≤ 1 := le_trans (min_le_right _ _) (nn (by norm_num))
  have coordinate_weight_family : (1 / 2 * 1 - 1 / 10 : ℝ≥0) ≤ 1 := le_trans tsub_le_self extend_rational_matrix_algebra
  have h_loc_838 : (1 / 2 * (1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have kappa6_1 : (1 / 2 * (1 / 2 * 1 + min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have h_loc_4616 : (1 / 2 * (1 / 2 * 1 + (1 / 2 * 1 - 1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact tsub_le_self) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 2 * 1) : ℝ≥0) : ℝ) ≤ 1))
  have h_loc_16150 : (1 / 2 * (1 + 1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have unit_subspace : (10 * min (1 / 2 * 1) (1 / 10) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((10 * (1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have h_loc_23412 : (1 / 2 * (min (1 / 2 * 1) (1 / 10) + 10 * min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _)
      (nn (by norm_num : ((1 / 2 * (1 / 10 + 10 * (1 / 10)) : ℝ≥0) : ℝ) ≤ 1))
  choose ζ₁ hζ₁ using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ rfl mem_prime_ideal_iff_dvd (le_refl _) q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ ((root_enumeration_1 r η k₀ α.2).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_5179 h_mem_1368 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) image_mem_of_dual_frames extend_rational_matrix_algebra q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_3763 h_arg_8881 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) h_mono h_loc_16150 q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ ((1 / 2 : ℝ≥0) • ((root_enumeration_1 r η k₀ α.2).concatenate_intervals h η +
        (1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η)), prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_mem_2060 h_loc_22117 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) mM bM q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ (fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0)),
        prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_7966 h_mem_338 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) power_series_ideal_1 coordinate_weight_family q₁' h2' h_loc_1378 :
      ∃ ζ : ResidueCellEstimate w sc q₁' (fun m μ => ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ - (1 / 10 : ℝ≥0)),
        prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_12000 h_arg_6450 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) power_series_ideal_1 coordinate_weight_family q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ (fun m μ => ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ - (1 / 10 : ℝ≥0)),
        prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_7389 h_arg_694 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) h_mono_12 h_loc_838 q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η)), prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_10415 h_arg_9476 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) kappa10_1 kappa6_1 q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0))), prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_4390 h_arg_3101 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) h_mono_2 h_loc_4616 q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ - (1 / 10 : ℝ≥0))), prime_power_residue_family_condition.ResidueMomentBounds ζ)
  choose h_arg_2126 h_arg_1684 using fun α : σ₀ × Fin (r + 1) =>
    (mem_top_of_lead_ne_zero α.2 _ (by simp) h_mono_9 h_loc_23412 q₁ h_loc_11792 h_le_3206 :
      ∃ ζ : ResidueCellEstimate w sc q₁ ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0))),
        prime_power_residue_family_condition.ResidueMomentBounds ζ)
  have ControlledDifferentialFactorization := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ rfl mem_prime_ideal_iff_dvd (le_refl _) q h_loc_11749 h_loc_3603 : Nonempty (w.InvariantPairApproximation sc q ((root_enumeration_1 r η k₀ α.2).concatenate_intervals h η)))
  have differential_coordinate_value := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) image_mem_of_dual_frames extend_rational_matrix_algebra q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η)))
  have h_loc_18468 := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) h_mono h_loc_16150 q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q ((1 / 2 : ℝ≥0) • ((root_enumeration_1 r η k₀ α.2).concatenate_intervals h η +
        (1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η))))
  have h_loc_24023 := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) mM bM q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q (fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0))))
  have h_loc_20293 := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) mM bM Q₂ h_loc_20636 h_loc_20140 :
      Nonempty (w.InvariantPairApproximation sc Q₂ (fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0))))
  have FS := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) power_series_ideal_1 coordinate_weight_family q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q (fun m μ => ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ - (1 / 10 : ℝ≥0))))
  have h_loc_23914 := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) h_mono_12 h_loc_838 q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η))))
  have h_loc_23397 := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) kappa10_1 kappa6_1 q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0)))))
  have h_loc_17675 := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) h_mono_2 h_loc_4616 q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ - (1 / 10 : ℝ≥0)))))
  have ConePolynomialRelations := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) h_iff_61 unit_subspace q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q ((10 : ℝ≥0) •
        fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0))))
  have h_loc_18115 := fun α : σ₀ × Fin (r + 1) =>
    (h_loc_21240 α.2 _ (by simp) h_mono_9 h_loc_23412 q h_loc_11749 h_loc_3603 :
      Nonempty (w.InvariantPairApproximation sc q ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0)))))
  have L1 := Y.upper ζ₁ hζ₁
  have h_loc_20496 : Le combine_residue_families_1 Y.y (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100))
      (δ₁ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) :=
    ⟨L1.1, fun A X h_le_5470 => by simpa only [FiniteIndexing_1.zero_add_family_apply] using L1.2 A X h_le_5470⟩
  have N2 := FiniteIndexing_1.weighted_product_comparison (1 / 2) (F := fun α => (ζ₁ α).toInv_100) (G := fun α => (h_arg_5179 α).toInv_100)
    (fun α => prime_power_residue_family_condition.invariant_pair_midpoint_estimate (1 / 2) (Q := q) H.family_eq h_loc_3603 hT (ControlledDifferentialFactorization α).some (differential_coordinate_value α).some (h_loc_18468 α).some (h_arg_8881 α)
      (hζ₁ α) (h_mem_1368 α))
  have L2 := le_of_square_corner_bounds h_loc_20496 N2
  have period_coordinate_list := prime_power_residue_family_condition.small_card_residue_bound (q' := fun _ => q₁) (q₁ := fun _ => q₁) (q₁' := fun _ => q₁') (1 / 10) Y.y
    (Inv_100.wei_100 fun α => (h_arg_5179 α).toInv_100) L2 Y.mod hT hσ (fun _ => H.family_eq) (fun _ => h_loc_21736) (fun _ => h_loc_21736)
  have h_ne_zero_1249 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have : (sc.T)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ h_loc_18580 (by norm_num)]
      norm_num
      linarith
    exact_mod_cast this
  have h_le_5931 : (1 / 10 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have dedekind_model_condition_3 := prime_power_residue_family_condition.uniform_weight_scale_estimate (q := fun _ : σ₀ × Fin (r + 1) => q₁) (q' := fun _ => q₁') (Q := fun _ => q)
    (a := fun α => (1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) (θ := 1 / 10) h_ne_zero_1249 h_le_5931 hT hσ
    h_arg_5179 h_mem_2060 h_arg_7966 h_arg_12000 h_mem_1368 h_loc_22117 h_mem_338 h_arg_6450 h_arg_7389 h_arg_10415 h_arg_4390 h_arg_694 h_arg_9476 h_arg_3101 (fun _ => h_loc_24669) (fun _ => H.family_eq)
    (fun _ => h_loc_3603) (fun α => ⟨differential_coordinate_value α, h_loc_24023 α, FS α⟩) (fun α => ⟨h_loc_23914 α, h_loc_23397 α, h_loc_17675 α⟩) (fun _ => Q₂)
    (fun _ => hQ₂) (fun _ => h_loc_20140) h_loc_20293
  have exponential_coordinate_list := le_of_square_corner_bounds period_coordinate_list dedekind_model_condition_3
  have lie_trace_nondegeneracy := le_smul exponential_coordinate_list 10
  have pairing_bound_of_geometric_decay : ∀ α : σ₀ × Fin (r + 1), (root_enumeration_certificate_at_scale_1 r η k₀ α.2).concatenate_intervals h η =
      (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (root_enumeration_1 r η k₀ α.2).concatenate_intervals h η) m μ) (1 / 10 : ℝ≥0) := by
    intro α
    rw [root_scale_certificate_bound r H.one_le_rank η k₀ α.2]
    exact FiniteIndexing_1.concatenate_intervals_map _ (fun x => 10 * min (1 / 2 * x) (1 / 10)) (by simp) h η
  have HomogeneousPresentation := FiniteIndexing_1.weighted_product_comparison (10 : ℝ≥0) (F := fun α => (h_mem_2060 α).toInv_100)
    (G := fun α => (FiniteIndexing_1.cast_residue_cell_weight (pairing_bound_of_geometric_decay α) (h_arg_11771 α)).toInv_100)
    (fun α => prime_power_residue_family_condition.invariant_pair_midpoint_estimate 10 (Q := q) H.family_eq h_loc_3603 hT (h_loc_24023 α).some (ConePolynomialRelations α).some (h_loc_18115 α).some (h_arg_1684 α) (h_loc_22117 α)
      (FiniteIndexing_1.residue_moment_bounds_transport (pairing_bound_of_geometric_decay α) (h_arg_928 α)))
  have PadicLieComparison := le_of_square_corner_bounds lie_trace_nondegeneracy HomogeneousPresentation
  have hpi : (Inv_100.wei_100 fun α => (FiniteIndexing_1.cast_residue_cell_weight (pairing_bound_of_geometric_decay α) (h_arg_11771 α)).toInv_100) = Inv_100.wei_100 fun α => (h_arg_11771 α).toInv_100 :=
    congrArg Inv_100.wei_100 (funext fun α => FiniteIndexing_1.transport_preserves_estimate_data (pairing_bound_of_geometric_decay α) (h_arg_11771 α))
  rw [hpi] at PadicLieComparison
  refine family_le_mono PadicLieComparison ?_
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    haveI := H.nonempty
    infer_instance
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h_le_783 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := Real.rpow_nonneg adj_101 _
  have h_le_7804 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := Real.rpow_nonneg adj_101 _
  have h_le_4250 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_21473 : (1000 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
    have a1 : Θ ^ 2 ≤ Θ ^ 20 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    have a2 : (1000 : ℝ) ≤ Θ ^ 20 := by nlinarith
    exact le_trans a2 (le_trans h_le_2948 (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)))
  have hlo_101 : 1000 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
      rw [← Real.rpow_add h_loc_18580]
      norm_num
    rw [hsplit, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left h_loc_21473 (Real.rpow_nonneg adj_101 _)
  have h_le_4991 : 0 ≤ WeightedIrreducibilityBounds := by rw [H.scale_eq_small_power]; exact Real.rpow_nonneg adj_101 _
  have h_loc_1518 : WeightedIrreducibilityBounds ≤ sc.T ^ 2 := by
    rw [H.scale_eq_small_power]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have h_loc_8506 : int_to_lex_product ((sc.T ^ 9)⁻¹) WeightedIrreducibilityBounds ≤ 2 * (sc.T ^ 2)⁻¹ :=
    ModularCounting.lex_product_le_inverse_sq h_loc_22210 (by positivity) le_rfl h_le_4991 h_loc_1518
  have h_le_7947 : 0 ≤ int_to_lex_product ((sc.T ^ 9)⁻¹) WeightedIrreducibilityBounds := Real.sqrt_nonneg _
  have hle_115 : h_arg_11968 ≤ sc.T := by
    refine le_trans H.le_hundredth_root ?_
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_5702 : sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hκ : h_arg_11968 * int_to_lex_product ((sc.T ^ 9)⁻¹) WeightedIrreducibilityBounds ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    calc h_arg_11968 * int_to_lex_product ((sc.T ^ 9)⁻¹) WeightedIrreducibilityBounds ≤ sc.T * (2 * (sc.T ^ 2)⁻¹) := mul_le_mul hle_115 h_loc_8506 h_le_7947 adj_101
      _ = 2 * sc.T⁻¹ := by field_simp
      _ ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by linarith
  rw [FiniteIndexing_1.sqrt_sum_const_mul_sqrt_sq (by positivity), FiniteIndexing_1.sqrt_sum_const_mul_sqrt_sq (by positivity)]
  set s := Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
  have f1 : em ≤ em * s := le_mul_of_one_le_right H.error_nonneg_1 hs
  have f2 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 * s := le_mul_of_one_le_right h_le_7804 hs
  have map_ring_bifiltration_exp_mul_exp : prime_power_residue_family_condition.neg_mul_error_bound sc 2 * s ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 * s := mul_le_mul_of_nonneg_right h_le_4250 (by linarith)
  have lie_bracket_matrix_intertwine : 1000 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 * s ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 * s := mul_le_mul_of_nonneg_right hlo_101 (by linarith)
  have bracket_eq_zero_of_fixed : 0 ≤ δ₁ * s := mul_nonneg H.delta_nonneg_2 (by linarith)
  push_cast
  nlinarith
end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3
