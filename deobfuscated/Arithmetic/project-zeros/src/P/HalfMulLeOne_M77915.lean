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
public import P.ResidueConditionMono_M52460
public import P.EntropyOfPowerBounds_M32286

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.FiniteWeightedSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Base

theorem affine_relations_comp {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (eq_zero_of_rat_mul_integral : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : RootEnumerationCertificate.AffineRelationSystem (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_2, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [house_zero_2 j k hj, eq_zero_of_rat_mul_integral], fun j k eva_108 => hsupp j k ?_⟩
  intro h0
  apply eva_108
  simp only [h0, eq_zero_of_rat_mul_integral]

theorem concatenate_intervals_comp_1 (P : RootEnumerationCertificate) (f : ℝ≥0 → ℝ≥0) (eq_zero_of_rat_mul_integral : f 0 = 0) (h η : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => f (P j k)) h η = fun j μ => f (P.concatenate_intervals h η j μ) := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs <;> simp [eq_zero_of_rat_mul_integral]

theorem million_mul_log_le {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_loc_3078 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have exh_100 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h_loc_3078)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right h_loc_3078 ht
  linarith

theorem half_mul_le_one {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem error_bound_one_le_nine {sc : RationalUltrascale} (pol_110 : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 + 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
  have adj_101 : 0 < sc.T := by linarith
  have finite_prime_condition_of_max_valuation_diff : prime_power_residue_family_condition.neg_mul_error_bound sc 4 = prime_power_residue_family_condition.neg_mul_error_bound sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101]
    norm_num
  have h_le_3817 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos adj_101 _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h_loc_102 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg adj_101.le _
  have h21 : 21 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    rw [finite_prime_condition_of_max_valuation_diff]
    calc 21 * (prime_power_residue_family_condition.neg_mul_error_bound sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = prime_power_residue_family_condition.neg_mul_error_bound sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h_loc_102
      _ = prime_power_residue_family_condition.neg_mul_error_bound sc 9 := mul_one _
  linarith

theorem separator_le_one (r i j : ℕ) (k : ℤ) : exists_integral_adjoint_separator r i j k ≤ 1 := by
  unfold exists_integral_adjoint_separator
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem root_certificate_le_one (η : ℝ) (m i j : ℕ) (k : ℤ) : root_enumeration_certificate_at_scale η m i j k ≤ 1 := by
  unfold root_enumeration_certificate_at_scale
  split_ifs
  · exact separator_le_one _ _ _ _
  · exact zero_le_one

theorem div_five_le_fifth {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 / 5 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem div_five_le_one {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  have := z.2
  linarith

theorem root_certificate_affine_relations_2 {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (scaled_root_enumeration_certificate η m i).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [scaled_root_enumeration_certificate, root_enumeration_certificate_at_scale]
    split_ifs
    · unfold exists_integral_adjoint_separator
      gcongr
    · exact le_rfl
  · simp only [scaled_root_enumeration_certificate]
    exact div_five_le_one (root_certificate_le_one η m i j k)
  · simp only [scaled_root_enumeration_certificate, root_enumeration_certificate_at_scale]
    split_ifs
    · unfold exists_integral_adjoint_separator
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by
        rw [le_div_iff₀ hm0]
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      simp [Real.toNNReal_eq_zero.2 (by linarith : (1 : ℝ) - ((i : ℝ) + j) / m ≤ 0)]
    · simp
  · have hb : admissible_scale_index η k := by
      by_contra hk
      apply eva_108
      simp [scaled_root_enumeration_certificate, root_enumeration_certificate_at_scale, hk]
    obtain ⟨h1, h2⟩ := hb
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hk))
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hk' hη.le)
      linarith
    · have hl : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := (Real.le_log_iff_exp_le (by norm_num)).2 h2
      have exc_100 : Real.log (8 / 5) < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlt : (k : ℝ) + 1 < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have : k + 1 < matrix_sequence_bound_1.integer_scale η := by
        unfold matrix_sequence_bound_1.integer_scale
        exact Int.lt_ceil.2 (by push_cast; exact hlt)
      omega

theorem root_profile_le_one {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) : (scaled_root_enumeration_certificate η m i).concatenate_intervals h η j μ ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · exact div_five_le_one (root_certificate_le_one η m i j _)
  · exact zero_le_one

theorem root_profile_le_fifth {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) :
    (scaled_root_enumeration_certificate η m i).concatenate_intervals h η j μ ≤ 1 / 5 := by
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · exact div_five_le_fifth (root_certificate_le_one η m i j _)
  · exact zero_le

theorem concatenate_fivefold {η : ℝ} (h : ℝ) (m i : ℕ) :
    (root_enumeration_certificate_at_scale η m i).concatenate_intervals h η = (5 : ℝ≥0) • (scaled_root_enumeration_certificate η m i).concatenate_intervals h η := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · simp only [scaled_root_enumeration_certificate]
    field_simp
  · simp

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.FiniteWeightedSums

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Base

set_option maxHeartbeats 800000 in
open FiniteWeightedSums in
theorem exists_uniform_modular_parameter_bound (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) (Inv_100.smul 5 (square_corner_bounds_lift (1 / 5) (fun _ : NormalizedWeightCoordinates κ m => W) y)) (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (5 * δ + neg_mul_error_bound sc 9) := by
  obtain ⟨tot_100, hC⟩ := ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums.entropy_of_power_bounds hH
  refine ⟨tot_100, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC ce hce
  refine ⟨0, c₁ + 10000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ H W _ h_loc_14161 h_le_7538 y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ _ _ _ dedekind_valuation double_le_scaled_pow
    _ _ h_loc_18341 _
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_lt_325 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hΘ : (100 : ℝ) ≤ Θ := H.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_18456 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) H.finite_family_condition_35
  have h_le_1820 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_loc_18456 (by positivity)
  have h_loc_6700 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_le_6265 := million_mul_log_le h_loc_6700
  have h_loc_3903 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow adj_101]; ring
  have h_loc_3391 : Θ ^ 3 ≤ Θ ^ 10 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_le_2591 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_le_5806 (by norm_num))
  have h_loc_13636 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_le_2591 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := H.exists_small_power_specialization
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.log_eq
    have hκ : (κ : ℝ) ≤ Θ := H.local_log_condition
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hσ : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : Θ * (2 * Θ) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_ne_zero_1249 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_loc_22210
    have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; ring
    rw [e]; linarith
  have hη : 0 < η := H.hη
  have complex_coordinates : η ≤ 1 / 50 := H.complex_coordinates
  have h_loc_17807 : η⁻¹ ≤ sc.T - 1 := by linarith [H.log_radius_bound]
  have hmn : m ≤ sc.n := H.nat_abs_le_level_bound
  have hm1 : 1 ≤ m := H.m_pos
  have box_parametrization_affine_relations : ∀ α : NormalizedWeightCoordinates κ m, (scaled_root_enumeration_certificate η m α.2).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η) := fun α => root_certificate_affine_relations_2 hη hm1 _
  have hp : ∀ (α : NormalizedWeightCoordinates κ m) j μ, (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ ≤ 1 := fun α j μ =>
    root_profile_le_one h m α.2 j μ
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_ne_zero_699 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have h_loc_10655 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_ne_zero_699.le (one_le_pow₀ pol_110)) h_loc_14161
  have hq4 : (W : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) h_loc_14161
  have h_le_5243 : Real.log N ≤ Θ := H.period_index_le_exp
  have h_mem_2319 : Real.log N + 30 * Real.log sc.T ≤ U := by linarith
  have h_le_6472 : sc.lo ≤ sc.Y := by
    obtain ⟨IntegralFieldRealization, h_le_7967⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    exact ((sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).1).trans (sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).2
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) H.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_5299 : (h * sc.T) ^ c ≤ sc.Y := le_trans H.exists_normal_closure_valuations.lower_scale_ge h_le_6472
  have h_le_6454 : 1 ≤ sc.Y := le_trans (one_le_pow₀ h_loc_7722) h_le_5299
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_loc_2689 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_6454
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have h_loc_15676 : ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q := by
    intro Q _ hQ
    have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hpos : 0 < sc.Y ^ sc.n * (h * sc.T) ^ c := by positivity
    rw [← Real.log_le_log_iff hpos h_ne_zero_368, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc' : Real.log ((h * sc.T) ^ c) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_le_5299
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) h_loc_2689]
  have valuation_matrix_extension_bound : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : NormalizedWeightCoordinates κ m),
      (∀ j μ, gg j μ = f ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q → Real.log Q ≤ sc.T →
      Nonempty (w.InvariantPairApproximation sc Q gg) := by
    intro f hf eq_zero_of_rat_mul_integral hf1 gg α hg Q _ hQ h_le_4437
    have has_independent_restrictions : gg = fun j μ => f ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst has_independent_restrictions
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (scaled_root_enumeration_certificate η m α.2 j k))
      H.exists_normal_closure_valuations hη complex_coordinates h_loc_17807 hmn (affine_relations_comp (box_parametrization_affine_relations α) f hf eq_zero_of_rat_mul_integral hf1)).1 Q (h_loc_15676 Q hQ) h_le_4437
    rwa [concatenate_intervals_comp_1 _ _ eq_zero_of_rat_mul_integral] at key
  have hex : ∀ (Q : NormalizedWeightCoordinates κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun j μ => min ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ) (1 / 5))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) (fun j μ => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ - 1 / 5)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η +
          fun j μ => min ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ) (1 / 5)))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η +
          fun j μ => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ - 1 / 5))) := by
    intro Q _ _ h_le_4437 α
    have h_loc_7882 := (h_le_4437 α).1
    have h_loc_14275 : Real.log (Q α) ≤ sc.T := by linarith [(h_le_4437 α).2]
    refine ⟨valuation_matrix_extension_bound (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => min z (1 / 5)) (fun _ _ h_loc_20426 => min_le_min_right _ h_loc_20426) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => z - 1 / 5) (fun _ _ h_loc_20426 => tsub_le_tsub_right h_loc_20426 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ h_loc_20426 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => half_mul_le_one (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 5)))
        (fun _ _ h_loc_20426 => by dsimp only; gcongr) (by simp)
        (fun z hz => half_mul_le_one ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275,
      valuation_matrix_extension_bound (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 5)))
        (fun _ _ h_loc_20426 => by dsimp only; gcongr) (by simp)
        (fun z hz => half_mul_le_one ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_loc_7882 h_loc_14275⟩
  have hcell : ∀ α : NormalizedWeightCoordinates κ m, ∃ ζ : ResidueCellEstimate w sc W
      (fun j μ => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η j μ - 1 / 5), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α
    have hε0 : 0 < ε := H.ε_pos
    have h5 : (5 : ℝ) ≤ 16 / ε := by
      rw [le_div_iff₀ hε0]; linarith [H.epsilon_le_one_div_hundred]
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => scaled_root_enumeration_certificate η m α.2 j k - 1 / 5)
      H.exists_normal_closure_valuations hη complex_coordinates h_loc_17807 hmn (affine_relations_comp (box_parametrization_affine_relations α) (fun z => z - 1 / 5) (fun _ _ h_loc_20426 => tsub_le_tsub_right h_loc_20426 _)
        (zero_tsub _) (fun z hz => tsub_le_self.trans hz))).2 W ?_ ?_
    · rwa [concatenate_intervals_comp_1 _ (fun z => z - 1 / 5) (zero_tsub _)] at key
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5 m) (by positivity)) h_le_7538
    · have := Real.log_le_log h_ne_zero_699 h_loc_10655
      linarith
  have exists_root_action_scalar := prime_power_residue_family_condition.modular_profile_approximation (p := fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η)
    (θ := (1 / 5 : ℝ≥0)) (q' := fun _ : NormalizedWeightCoordinates κ m => W)
    h_loc_22471 hσ hU' hθ h_ne_zero_1249 hp (fun _ => hq4) (fun _ => h_mem_2319) y hex hcell h_loc_18341
  have h_le_6401 : siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η)
      (square_corner_bounds_lift (1 / 5) (fun _ : NormalizedWeightCoordinates κ m => W) y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (δ + neg_mul_error_bound sc 4) := by
    convert exists_root_action_scalar using 2 with α
    funext j μ
    exact (inf_of_le_left (root_profile_le_fifth h m _ _ _)).symm
  have h_loc_22310 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_exists_9 : ∀ (Q : NormalizedWeightCoordinates κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) ((scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η)) := by
    intro Q _ _ h_le_4437 α
    exact valuation_matrix_extension_bound (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α)
      (h_le_4437 α).1 (by linarith [(h_le_4437 α).2])
  have grading_compatibility_of_conjugation := prime_power_residue_family_condition.invariant_family_extension_1 (q := fun _ : NormalizedWeightCoordinates κ m => N) (y := square_corner_bounds_lift (1 / 5) (fun _ : NormalizedWeightCoordinates κ m => W) y)
    (p := fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 10 * Real.log sc.T) (δ := δ + neg_mul_error_bound sc 4) h_loc_22471 hσ h_loc_22310 5
  have h_le_516 := grading_compatibility_of_conjugation h_exists_9
  have h_mem_1470 := h_le_516 h_le_6401
  have h_loc_24996 : (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) =
      fun α => (5 : ℝ≥0) • (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η := by
    funext α
    exact concatenate_fivefold h m α.2
  rw [h_loc_24996]
  refine ScaledFiltrationCompatibility.residue_condition_mono le_rfl ?_ h_mem_1470
  have hb := error_bound_one_le_nine pol_110 (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
  have h4 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg adj_101.le _
  have h1 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg adj_101.le _
  have integral_polynomial_hypothesis_of_aux_conditions : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  linarith

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights
