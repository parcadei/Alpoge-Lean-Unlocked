module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341
public import P.ExistsUniformPairApproximationBound_M60352
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EquivariantBijectionTransfer_M27969
public import P.SiegelUniformizationFstOfProd_M63204
public import P.ExistsResidueMeasureThreshold_M36219
public import P.RootCertificatePairEstimate_M97923
public import P.SqrtSumConstMulSqrtSq_M22317
public import P.ResidueShiftAssocExceptionCard_M42113

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

private theorem siegel_family_ext {w : FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {ξ ζ : Inv_100 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  simp only at h
  subst h
  rfl

private theorem bijective_combine_residues {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => combine_residue_families_1 a d := by
  refine ⟨fun a a' h => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩⟩
  · funext α
    have := congrFun h α
    simp only [combine_residue_families_1] at this
    exact add_right_cancel this
  · funext α
    simp only [combine_residue_families_1, sub_add_cancel]

private abbrev shift_box_pair {σ : Type} {q₁ q₁' q₃ : ℕ} (d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))
    (c : Box fun _ : σ => q₃) : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') :=
  (d.1, combine_residue_families_1 d.2 c)

private theorem shift_box_pair_map {σ : Type} {q₁ q₁' q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') => shift_box_pair d c := by
  have hb := bijective_combine_residues (Q := fun _ : σ => q₁') c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [shift_box_pair, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem box_pair_translation_bijective {σ : Type} {q q₂ q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂) => split_box_pair p c := by
  have hb := bijective_combine_residues (Q := fun _ : σ => q₂) c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [split_box_pair, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem lex_product_le_inv_sq {T τ S : ℝ} (hT : 2 ≤ T) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (T ^ 9)⁻¹) (hS : S ≤ T)
    (hS0 : 0 ≤ S) : com_125.int_to_lex_product τ S ≤ (T ^ 2)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  unfold com_125.int_to_lex_product
  have neg_three_quarters_lt_im : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 6)⁻¹ := by
    have h1 : τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
    have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ ((27 : ℝ) / 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
      norm_num
    have eval_zero_combination_eq_sq : T ^ (6 : ℝ) = T ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast T 6
    have h3 : (T ^ ((27 : ℝ) / 4))⁻¹ ≤ (T ^ 6)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← eval_zero_combination_eq_sq]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  have h_mem_1138 : τ * S ≤ (T ^ 8)⁻¹ := by
    calc τ * S ≤ (T ^ 9)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = (T ^ 8)⁻¹ := by field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u : ℝ := (T ^ 2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h_lt_332 : u ≤ 1 / 4 := by
    rw [hu, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have eval_zero_combination_eq_sq : (T ^ 6)⁻¹ = u ^ 3 := by rw [hu, inv_pow, ← pow_mul]
  have differential_control_of_integrality : (T ^ 8)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [eval_zero_combination_eq_sq] at neg_three_quarters_lt_im
  rw [differential_control_of_integrality] at h_mem_1138
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4]

private theorem box_lex_error_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {h_arg_11968 τ : ℝ}
    (hΛ : h_arg_11968 ≤ sc.T ^ (1 / 100 : ℝ)) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (sc.T ^ 9)⁻¹) {s : ℝ} (hs : 1 ≤ s) :
    2 * (h_arg_11968 * com_125.int_to_lex_product ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + prime_power_residue_family_condition.neg_mul_error_bound sc 3) +
        (h_arg_11968 + 20) * com_125.int_to_lex_product τ (sc.T ^ (1 / 1000 : ℝ)) + (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + prime_power_residue_family_condition.neg_mul_error_bound sc 1) * s ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 9 * s := by
  have h_loc_18083 : (100 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_loc_16174 : (11 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact le_trans (by norm_num) h1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_3549 : ∀ {x : ℝ}, x ≤ 1 → sc.T ^ x ≤ sc.T := fun hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 hx
  have hS : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := h_le_3549 (by norm_num)
  have hS0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_lt_92 := lex_product_le_inv_sq (by linarith) (by positivity) le_rfl hS hS0
  have h_ne_zero_831 := lex_product_le_inv_sq (by linarith) h_le_4907 hτ hS hS0
  have hle_115 : h_arg_11968 ≤ sc.T := le_trans hΛ (h_le_3549 (by norm_num))
  have h_loc_11451 : (0 : ℝ) ≤ com_125.int_to_lex_product ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have h_loc_5480 : (0 : ℝ) ≤ com_125.int_to_lex_product τ (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have h_loc_2219 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by field_simp
  have hA : h_arg_11968 * com_125.int_to_lex_product ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
    rw [← h_loc_2219]; exact mul_le_mul hle_115 h_lt_92 h_loc_11451 adj_101.le
  have hB : (h_arg_11968 + 20) * com_125.int_to_lex_product τ (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * sc.T⁻¹ := by
    rw [← h_loc_2219, ← mul_assoc]; exact mul_le_mul (by linarith) h_ne_zero_831 h_loc_5480 (by linarith)
  have hlo_101 : ∀ k : ℕ, prime_power_residue_family_condition.neg_mul_error_bound sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun _ => rfl
  have h_lt_1240 : ∀ k : ℕ, k ≤ 4 → prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := fun k hk => by
    rw [hlo_101, hlo_101]
    apply Real.rpow_le_rpow_of_exponent_le pol_110
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h_loc_17865 : sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    rw [hlo_101, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_5274 : 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    have hp : (11 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) :=
      le_trans h_loc_16174 (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
    rw [hlo_101, hlo_101]
    calc 11 * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) ≤
          sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [← Real.rpow_add adj_101]; ring_nf
  have he1 := h_lt_1240 1 (by norm_num)
  have h_loc_4200 := h_lt_1240 3 (by norm_num)
  have he0 : (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by rw [hlo_101]; positivity
  have h_le_4211 : (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by rw [hlo_101]; positivity
  have h_lt_227 : (0 : ℝ) ≤ sc.T⁻¹ := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (add_nonneg h_lt_227 h_le_4211) h_lt_227)]

private theorem exists_small_scale_parameters {ce c : ℕ} (hce : 20 ≤ ce) (hc : 3000 ≤ c) {Θ B x : ℝ} {sc : RationalUltrascale} {h η : ℝ}
    {M : ℕ} (hS : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h) (hst : UltrascaleParameterBounds c Θ sc h η M) :
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc ∧ Θ ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Θ * (sc.T ^ 10)⁻¹ ≤ (sc.T ^ 9)⁻¹ ∧ 1 ≤ sc.T := by
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hst.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have ten_101 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 hc) hst.pow_le
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by norm_num)) ten_101
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans h_le_5806 theta_pow_le_scale_1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hlo_102 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ := by linarith
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (pow_le_pow_right₀ h_le_5806 (by norm_num)) ten_101
  refine ⟨⟨?_, le_trans hst.log_growth_bound_1 hlo_102, ?_⟩, hlo_102, ?_, pol_110⟩
  · calc (10 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (100 : ℝ) ^ 3000 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      _ ≤ Θ ^ 3000 := pow_le_pow_left₀ (by norm_num) h_loc_7234 _
      _ ≤ sc.T := ten_101
  · rw [hS.eval_fderiv_eq_sum, Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)
  · calc Θ * (sc.T ^ 10)⁻¹ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right theta_pow_le_scale_1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp

theorem orbit_scale_estimate (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → RootEnumerationCertificate)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    ∀ ζ : ∀ α, ResidueCellEstimate w sc q₃ ((b α).concatenate_intervals h η), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le split_box_pair (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) (fun _ : σ => q₂) Y.y) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
        ((C * δ₁ + C * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_arg_7824, blo_104⟩ := FiniteIndexSet_1.root_certificate_pair_estimate hH
  obtain ⟨h_arg_6660, hM⟩ := exists_residue_measure_threshold hH
  refine ⟨max (max h_arg_7824 h_arg_6660) 20, 3, fun ce hce => ?_⟩
  obtain ⟨relation_idempotent_presentation, h_loc_7048⟩ := blo_104 ce (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hce)
  obtain ⟨scaled_observable_family, hcM⟩ := hM ce (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hce)
  refine ⟨max (max relation_idempotent_presentation scaled_observable_family) 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y ζ hζ
  obtain ⟨hT, theta_pow_le_scale_1, h_le_2591, pol_110⟩ :=
    exists_small_scale_parameters (le_trans (le_max_right _ _) hce) (le_trans (le_max_right _ _) hc) H.exists_normal_closure_valuations H.step
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names theta_pow_le_scale_1
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have hle : ∀ {u v : ℕ}, (u : ℝ) * sc.T ^ 10 ≤ v → (u : ℝ) ≤ v := fun h' =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) h'
  have h_loc_14045 : (q₃ : ℝ) ≤ q₁' := hle H.mul_tenth_pow_le
  have h_loc_9452 : (q₁' : ℝ) ≤ q₁ := hle H.modulus_mul_pow_le
  have h_loc_4636 : (q₁ : ℝ) ≤ q := hle H.family_eq
  have exh_100 : ∀ (u : ℕ) [NeZero u], (u : ℝ) ≤ q → Real.log u ≤ sc.T ^ (1 / 1000 : ℝ) := fun u _ hu => by
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))
    exact le_trans (Real.log_le_log hu0 hu) (le_trans H.measure_eq_1 theta_pow_le_scale_1)
  have theta_pair_condition := h_loc_7048 c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H
  have J₁ : ∀ α, w.InvariantPairApproximation sc q₁ ((b α).concatenate_intervals h η) := fun α =>
    (theta_pair_condition α q₁ (le_trans h_loc_14045 h_loc_9452) h_loc_4636).some
  have J₁' : ∀ α, w.InvariantPairApproximation sc q₁' ((b α).concatenate_intervals h η) := fun α =>
    (theta_pair_condition α q₁' h_loc_14045 (le_trans h_loc_9452 h_loc_4636)).some
  have J₀ : ∀ α, w.InvariantPairApproximation sc q ((b α).concatenate_intervals h η) := fun α =>
    (theta_pair_condition α q (le_trans h_loc_14045 (le_trans h_loc_9452 h_loc_4636)) le_rfl).some
  choose ζ₁ h_arg_14294 hζ₁ using fun α => prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT (exh_100 q₁ h_loc_4636) (J₁ α)
  choose h_arg_11771 h_arg_13694 h_arg_928 using fun α => prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT (exh_100 q₁' (le_trans h_loc_9452 h_loc_4636)) (J₁' α)
  have h1 := prime_power_residue_family_condition.siegel_family_residue_shift_estimate (q := fun _ : σ => q) (q' := fun _ : σ => q₂) (q₁ := fun _ : σ => q₁)
    (q₁' := fun _ : σ => q₁') (1 / 2) Y.y _ (Y.upper ζ₁ hζ₁) Y.mod hT hσ (fun _ => H.family_eq)
    (fun _ => H.scaled_modulus_le) (fun _ => H.modulus_mul_pow_le)
  have hq4 : (q₁' : ℝ) * sc.T ^ 4 ≤ q₁ := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) H.modulus_mul_pow_le
  have h2 := FiniteIndexData.le_of_square_corner_bounds h1 (ResidueSetMeasure_1.residue_moment_family_compare (q := fun _ : σ => q₁)
    (q' := fun _ : σ => q₁') (Q := fun _ : σ => q) hT hσ ζ₁ h_arg_11771 hζ₁ h_arg_928 (fun _ => hq4) (fun _ => H.family_eq)
    (fun _ => exh_100 q le_rfl) J₀ J₁ J₁')
  have hfc : ∀ α, Le (prime_power_residue_family_condition.residue_shift_2 q₁' q₃) (h_arg_11771 α).toInv_100 (ζ α).toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 1) := fun α => by
    rw [h_arg_13694 α]
    exact prime_power_residue_family_condition.invariant_pair_scale_comparison (fun _ _ => le_rfl) (J₁' α) (J₁' α) H.modulus_mul_pow_le (exh_100 q₁ h_loc_4636) (J₁ α) (hζ α)
      H.mul_tenth_pow_le (exh_100 q₁' (le_trans h_loc_9452 h_loc_4636)) hT
  have hpi : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (h_arg_11771 α).toInv_100) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
      (Real.sqrt (∑ _α : σ, prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2)) := FiniteIndexData.weighted_product_estimate_1 hfc
  have commute_adjoin_of_commute_pow := FiniteModelMeasure.equivariant_bijection_transfer (FiniteIndexData.le_smul hpi (1 / 2))
    (snd_projection_condition (Φ := Box fun _ : σ => q₁)) (act' := shift_box_pair) shift_box_pair_map (fun _ _ => rfl)
  have hpz := FiniteModelMeasure.invariant_family_comparison_zero (w := w) (act := (shift_box_pair : _ → (Box fun _ : σ => q₃) → _)) shift_box_pair_map
    (1 / 2) (Prod.fst : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') → _) (fun _ _ => rfl)
  have log_height_add_le_of_finrank_le := FiniteIndexData.lintegral_le_of_exceptional_set hpz commute_adjoin_of_commute_pow
  have height_bound_scaled_monomial : Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (h_arg_11771 α).toInv_100)) =
      FiniteIndexData.add (square_corner_bounds_map (1 / 2) Prod.fst (exists_bounded_local_ideal_expansion : Inv_100 w ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))))
        (exi_108 Prod.snd snd_projection_condition (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (h_arg_11771 α).toInv_100))) := by
    apply siegel_family_ext
    funext Z
    simp [Inv_100.box, Inv_100.joint_siegel_element, FiniteIndexData.add, Inv_100.combine_siegel_families, square_corner_bounds_map, exists_bounded_local_ideal_expansion, exi_108, Inv_100.exi_108, Inv_100.differential_height_data_of_coordinates_2, Inv_100.smul]
  have house_zero_2 : FiniteIndexData.add (exists_bounded_local_ideal_expansion : Inv_100 w (Box fun _ : σ => q₃)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) =
      Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ α).toInv_100) := by
    apply siegel_family_ext
    funext X
    simp [FiniteIndexData.add, Inv_100.combine_siegel_families, exists_bounded_local_ideal_expansion]
  rw [house_zero_2, ← height_bound_scaled_monomial] at log_height_add_le_of_finrank_le
  have hMod := hcM c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  have h_loc_23665 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have h_loc_20431 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have h_le_4907 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * q₃ / q₁' := by positivity
  have h_loc_3371 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ (sc.T ^ 9)⁻¹ := by
    have h3 : (q₃ : ℝ) / q₁' ≤ (sc.T ^ 10)⁻¹ := by
      rw [div_le_iff₀ h_loc_23665]
      calc (q₃ : ℝ) = q₃ * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
        _ ≤ q₁' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right H.mul_tenth_pow_le (inv_nonneg.mpr h_loc_20431.le)
        _ = (sc.T ^ 10)⁻¹ * q₁' := mul_comm _ _
    calc (Fintype.card σ : ℝ) * q₃ / q₁' = (Fintype.card σ : ℝ) * ((q₃ : ℝ) / q₁') := mul_div_assoc _ _ _
      _ ≤ Θ * (sc.T ^ 10)⁻¹ :=
          mul_le_mul H.step.names h3 (by positivity) (le_trans (by norm_num) H.step.ge)
      _ ≤ _ := h_le_2591
  have hτ1 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ 1 := le_trans h_loc_3371 (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110))
  have hW := FiniteResidueChoice.residue_shift_assoc_exception_card (σ := σ) q q₂ q₁ q₁' q₃ (by exact_mod_cast h_loc_14045)
  have h3 := FiniteIndexData.shift_box_relation_comp (act := prime_power_residue_family_condition.residue_box_pair_transform) (shift_box_pair := shift_box_pair) (h_arg_9646 := split_box_pair) h2 log_height_add_le_of_finrank_le box_pair_translation_bijective h_le_4907 hτ1
    (by convert hW) hMod
  refine FiniteIndexData.family_le_mono h3 ?_
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) := by
    have : (1 : ℝ) ≤ Fintype.card σ := by
      have := Fintype.card_pos_iff.mpr H.nonempty
      exact_mod_cast this
    exact Real.one_le_sqrt.mpr this
  have h_loc_20242 : (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _α : σ, prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2) = prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h_loc_20242,
      mul_comm]
  have htail := box_lex_error_bound hT H.le_hundredth_root h_le_4907 h_loc_3371 hs1
  rw [hsq]
  rw [H.scale_eq_small_power]
  have hem := mul_le_mul_of_nonneg_left hs1 H.error_nonneg_1
  have hd := mul_nonneg H.delta_nonneg_2 (le_trans zero_le_one hs1)
  norm_num
  nlinarith [htail, hem, hd]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2
