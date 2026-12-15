module
public import P.EqZeroOfGridVanishing_M91130
public import P.WeightedProductBound_M66799
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.Height_M61984
public import P.EventuallyPlaneIntegralEstimate_M12749
public import P.ModularScaleInduction_M56437
public import P.BoundedMultiplierOfCellBounds_M59387
public import P.ExistsModularScaleParameters_M37165
public import P.UltrascaleBoundsAnti_M01033
public import P.MemBallIntervalIff_M72078
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.AnalyticMatrixBoundsMono_M33598
public import P.PowLeRpowInvOfPowMulLe_M78781
public import P.LogCardWeightBound_M11212

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteEntropy

open ExtendedRiemannHypothesis_1.Base com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem residue_moment_induction {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {ι : Type} {a b : ι → ℕ → ℝ → ℝ≥0}
    (e : a = b) {P : (ι → Inv_100 w (ZMod q)) → Prop}
    (h : ∀ ζ : ∀ i, ResidueCellEstimate w sc q (a i), (∀ i, prime_power_residue_family_condition.ResidueMomentBounds (ζ i)) → P fun i => (ζ i).toInv_100) :
    ∀ ζ : ∀ i, ResidueCellEstimate w sc q (b i), (∀ i, prime_power_residue_family_condition.ResidueMomentBounds (ζ i)) → P fun i => (ζ i).toInv_100 := by
  subst e; exact h

set_option maxHeartbeats 800000 in
theorem modular_estimate_of_signed_pairing (hH : com_125.galois_field_measure_condition) (hT : SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∃ C₁ K c : ℕ,
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ U β : ℝ) (n κ kl linear_approximation_filter rational_matrix_point_condition R W q q₁ : ℕ) [NeZero q] [NeZero q₁],
      ModularScaleParameters ce C₁ c B x sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R → 0 ≤ x → 0 < β → β ≤ 1 / 20 → η ≤ 1 / 10000 →
      (R : ℝ) ≤ nonnegative_scale_2 h * Θ ^ (C₁ + 1) →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ rational_matrix_point_condition →
      (rational_matrix_point_condition : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (RootScaleBounds w sc h η β n (Fin κ) q q₁ (fun α => root_enumeration_certificate_at_scale η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-A))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0) := by
  have adj_101 := hT
  obtain ⟨c₀, h_loc_9550⟩ := adj_101
  obtain ⟨common_divisor_coordinates, bounded_field_representation⟩ := height_1 hH
  obtain ⟨el, period_action_compatible⟩ := eventually_plane_integral_estimate hH hT
  obtain ⟨ev, invariant_form_coordinates⟩ := modular_scale_induction hH
  obtain ⟨em, SurjectiveParabolicLieEndomorphism⟩ := bounded_multiplier_of_cell_bounds hH
  obtain ⟨eval_append_rename_right, bounded_hypersurface_transform⟩ := exists_modular_scale_parameters_1 hH
  refine ⟨c₀ + common_divisor_coordinates + el + ev + em + eval_append_rename_right, fun ce hce => ?_⟩
  obtain ⟨_, differential_continuity_condition_35, eq_zero_of_forall_lie_eq_zero, weighted_degree_sequence_condition⟩ := h_loc_9550 ce (by omega)
  obtain ⟨ScaledLaurentMonomialData, bounded_field_representation⟩ := bounded_field_representation ce (by omega) differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero
  obtain ⟨IterateGrowthBounds, commuting_span_involution_bound, invariant_form_coordinates⟩ := invariant_form_coordinates ce (by omega) differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero
  obtain ⟨FilteredCoefficientConditions, cm, SurjectiveParabolicLieEndomorphism⟩ := SurjectiveParabolicLieEndomorphism ce (by omega)
  obtain ⟨ValuationPullbackBounds, cr, bounded_hypersurface_transform⟩ := bounded_hypersurface_transform ce (by omega)
  obtain ⟨ExtendedAuxiliaryPolynomialBounds, h_loc_13343⟩ : ∃ ExtendedAuxiliaryPolynomialBounds : ℝ, ExtendedAuxiliaryPolynomialBounds = 2 * ((ScaledLaurentMonomialData : ℝ) + 1) ^ 2 + 10 * ((differential_continuity_condition_35 : ℝ) + 1) + 100 := ⟨_, rfl⟩
  refine ⟨ExtendedAuxiliaryPolynomialBounds, by rw [h_loc_13343]; positivity, fun A => ?_⟩
  obtain ⟨SubspaceDivisorData, cl, period_action_compatible⟩ := period_action_compatible ce (by omega) differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero (A + 2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = differential_continuity_condition_35 + ScaledLaurentMonomialData + IterateGrowthBounds + FilteredCoefficientConditions + ValuationPullbackBounds + SubspaceDivisorData + 16 := ⟨_, rfl⟩
  obtain ⟨ch, bounded_field_representation⟩ := bounded_field_representation (C₁ + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C₁ + 1 + ScaledLaurentMonomialData + IterateGrowthBounds + FilteredCoefficientConditions + ValuationPullbackBounds + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 20000 * (K + ⌈A⌉₊ + 10) + c₀ + eq_zero_of_forall_lie_eq_zero + commuting_span_involution_bound + cm + cr + cl + ch := ⟨_, rfl⟩
  refine ⟨C₁, K, c, ?_⟩
  intro B x w sc h η ε Θ U β n κ kl linear_approximation_filter rational_matrix_point_condition R W q q₁ _ _ hS hx hβ hβ' hη hR hq₁ hlo_172 hqW h_loc_14161 h_loc_9699 hU₁ hU₂
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have hn1 : 1 ≤ n := hS.m_pos
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have congruent_one_pow : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hS.ε_pos).mpr (by linarith [hS.epsilon_le_one_div_hundred])
  have h_le_1469 : (1 : ℝ) ≤ κ := by
    rw [hS.kappa_eq_ceil_inv_sq]; exact (one_le_pow₀ congruent_one_pow).trans (Nat.le_ceil _)
  have h_loc_2111 : (1 : ℝ) ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le h_le_1469 h_loc_6540
  have hme_102 : sc.T ^ c ≤ h := hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_6305 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_3732 : (1 : ℝ) ≤ h := h_le_6305.trans hme_102
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have polynomial_condition_6 : (1 : ℝ) ≤ W := (one_le_mul_of_one_le_of_one_le tangent_size_one_of_height_axioms h_ne_zero_1243).trans hqW
  have h_le_5999 : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have h_loc_15066 : ∀ (a y : ℝ) (C' c' : ℕ), 1 ≤ a → 1 ≤ y → C' ≤ C₁ → c' ≤ c →
      a * (C' : ℝ) ^ n * ((κ : ℝ) * n) ^ C' * y ^ c' ≤ a * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * y ^ c := by
    intro a y C' c' ha hy hC hc'
    have ha0 : 0 ≤ a := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1 : (C' : ℝ) ^ n ≤ (C₁ : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) n
    have h2 : ((κ : ℝ) * n) ^ C' ≤ ((κ : ℝ) * n) ^ C₁ := pow_le_pow_right₀ h_loc_2111 hC
    have h3 : y ^ c' ≤ y ^ c := pow_le_pow_right₀ hy hc'
    apply mul_le_mul _ h3 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg ha0 (by positivity)) (by positivity))
    apply mul_le_mul _ h2 (by positivity) (mul_nonneg ha0 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 ha0
  have h_loc_22156 : (1 : ℝ) ≤ rational_matrix_point_condition := le_trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le polynomial_condition_6 (one_le_pow₀ h_le_5999)) (one_le_pow₀ h_loc_2111)) h_le_6305) h_loc_14161
  have : NeZero W := ⟨by exact_mod_cast (show (W : ℝ) ≠ 0 by linarith)⟩
  have : NeZero rational_matrix_point_condition := ⟨by exact_mod_cast (show (rational_matrix_point_condition : ℝ) ≠ 0 by linarith)⟩
  have scaled_root_bound : ∀ k p : ℕ, 0 < k → k * p ≤ c → Θ ^ p ≤ sc.T ^ ((k : ℝ)⁻¹) :=
    fun k p hk hp => LogarithmicEstimate.pow_le_rpow_inv_of_pow_mul_le h_le_5806 hS.finite_family_condition_35 hk hp
  have h_loc_21473 : ∀ p : ℕ, 1000 * p ≤ c → Θ ^ p ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro p hp
    have := scaled_root_bound 1000 p (by norm_num) hp
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have h_loc_22993 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_15482 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_11769 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have exh_100 : 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 := LogarithmicEstimate.log_le_small_power h_loc_18580
    ((pow_le_pow_left₀ (by norm_num) hS.hundred_le_theta 10).trans (scaled_root_bound 2000 10 (by norm_num) (by omega)))
  have h_loc_20242 : ∀ i, 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc i := fun i => by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg h_loc_18580.le _
  have h_loc_4071 : ∀ i j : ℕ, i ≤ j → prime_power_residue_family_condition.neg_mul_error_bound sc i ≤ prime_power_residue_family_condition.neg_mul_error_bound sc j := by
    intro i j hij
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    apply Real.rpow_le_rpow_of_exponent_le pol_110
    have : ((1 : ℝ) / 3) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    linarith
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_5989 : prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ Θ ^ (-A) / 100 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; exact LogarithmicEstimate.negative_power_le_theta_bound h_loc_18580 hS.hundred_le_theta (scaled_root_bound 19683 _ (by norm_num) (by omega))
  have hS0 := hS.mono hx (show 0 ≤ C₁ by omega) (show c₀ ≤ c by omega)
  have hST := hS.mono hx (show differential_continuity_condition_35 ≤ C₁ by omega) (show eq_zero_of_forall_lie_eq_zero ≤ c by omega)
  have h_loc_24376 := hS.mono hx (show ScaledLaurentMonomialData ≤ C₁ by omega) (show ch ≤ c by omega)
  have h_loc_7240 := hS.mono hx (show SubspaceDivisorData ≤ C₁ by omega) (show cl ≤ c by omega)
  have h_loc_24510 := hS.mono hx (show IterateGrowthBounds ≤ C₁ by omega) (show commuting_span_involution_bound ≤ c by omega)
  have h_loc_22687 := hS.mono hx (show FilteredCoefficientConditions ≤ C₁ by omega) (show cm ≤ c by omega)
  have h_loc_15499 := hS.mono hx (show ValuationPullbackBounds ≤ C₁ by omega) (show cr ≤ c by omega)
  have h_loc_2635 : FiniteMeasureScaleBounds c₀ sc hS.eq_zero_of_grid_vanishing := by
    refine ⟨⟨?_, hS.mem_log_set⟩, hS0.wide⟩
    rw [hS.exists_normal_closure_valuations.eval_fderiv_eq_sum]
    exact inv_anti₀ (pow_pos h_loc_18580 _) (pow_le_pow_right₀ pol_110 (by omega))
  have hϖ : ((nonnegative_scale_2 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
    unfold nonnegative_scale_2; exact Real.coe_toNNReal _ (by linarith)
  have hRT : (R : ℝ) ≤ nonnegative_scale_2 h * sc.T := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ h_le_5806 (by omega)).trans hS.finite_family_condition_35
  obtain ⟨𝓔, eva_108, hinj, noe_100, h_arg_5758⟩ := weighted_degree_sequence_condition w sc hS.eq_zero_of_grid_vanishing h_loc_2635 hST.wide hST.finite_family_bound_17 hST.exists_normal_closure_valuations.growth_pow_le_lambda hS.exists_normal_closure_valuations.eval_fderiv_eq_sum hS.exists_small_power_specialization
    ε Θ n κ hS.ε_pos hS.epsilon_le_one_div_hundred (by show η ≤ 1 / 10; linarith [hS.complex_coordinates]) hS.kappa_eq_ceil_inv_sq hn1 hS.nat_abs_le_level_bound hS.log_eq hS.local_log_condition hS.scale_upper_bound_1
    hS.log_bound_trans hS.hundred_le_theta hST.finite_weight_condition_5 hST.finite_family_condition_35 (nonnegative_scale_2 h) kl kl linear_approximation_filter le_rfl (le_of_eq rfl)
    (by
      rw [hϖ]; simp only [ModularScaleParameters.eq_zero_of_grid_vanishing, finite_ball_parameters]
      rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    hS.steps_eq_ceil_log_two hS.reindex_apply_2 rational_matrix_point_condition hST.eight_le_level hS.period_index_le_exp
  obtain ⟨-, h_loc_20883, h_arg_3519, -⟩ := h_arg_5758 R hST.five_mul_le_radius hRT
  have h_lt_762 := bounded_field_representation B x w sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R h_loc_24376 𝓔 ⟨eva_108, hinj, noe_100⟩ hR
  have h_loc_16224 : ∀ C' : ℕ, C' ≤ C₁ → (C' : ℝ) ≤ Θ := fun C' h' => le_trans (by exact_mod_cast h') hS.finite_weight_condition_5
  have h_loc_1916 : (n : ℝ) ≤ Θ := hS.log_eq
  have h_loc_6687 : (κ : ℝ) ≤ Θ := hS.local_log_condition
  have h_le_5243 : Real.log (rational_matrix_point_condition : ℝ) ≤ Θ := hS.period_index_le_exp
  have h_le_3037 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_loc_2111
  have h_le_2168 : 0 ≤ Real.log (rational_matrix_point_condition : ℝ) := Real.log_nonneg h_loc_22156
  have h_loc_1931 : (nonnegative_scale_2 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have h_loc_15942 : (ScaledLaurentMonomialData : ℝ) ≤ Θ := h_loc_16224 ScaledLaurentMonomialData (by omega)
  obtain ⟨h_loc_24386, hX⟩ := LogarithmicEstimate.log_parameter_scale_bound (ScaledLaurentMonomialData := ScaledLaurentMonomialData) hS.hundred_le_theta h_loc_15942 h_loc_1916 h_loc_6687 h_loc_2111 h_loc_22156 h_le_5243 (by positivity) h_loc_1931
    ((pow_le_pow_right₀ h_le_5806 (by omega)).trans hS.finite_family_condition_35)
  have h_ne_zero_444 : 0 ≤ (ScaledLaurentMonomialData : ℝ) * nonnegative_scale_2 h * n ^ 2 * (κ * (n + 1) * (Real.log rational_matrix_point_condition + ScaledLaurentMonomialData * n + ScaledLaurentMonomialData * Real.log (κ * n))) + sc.T ^ ch :=
    add_nonneg h_loc_24386 (pow_nonneg h_loc_18580.le _)
  have h_loc_16627 : (5 * (n : ℝ))⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_loc_4559 : (0 : ℝ) ≤ (5 * (n : ℝ))⁻¹ := by positivity
  have h_loc_17076 := mul_le_mul_of_nonneg_right h_loc_16627 h_ne_zero_444
  have h_loc_6353 := mul_nonneg h_loc_4559 h_ne_zero_444
  have hTs : ∀ c' : ℕ, c' + 1 ≤ c → sc.T ^ c' * 100 ≤ h := by
    intro c' hc'
    have h1 : sc.T ^ (c' + 1) ≤ h := (pow_le_pow_right₀ pol_110 hc').trans hme_102
    rw [pow_succ] at h1
    have := mul_le_mul_of_nonneg_left sc.hundred_le_thirtieth_power (pow_nonneg h_loc_18580.le c')
    linarith
  have h_loc_16353 : 100 * h ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_left sc.hundred_le_thirtieth_power (show (0 : ℝ) ≤ h by linarith)
    linarith
  have h_le_7948 : ∀ a : ℕ, a + 1 ≤ K → Θ ^ a * 100 ≤ Θ ^ K := by
    intro a ha
    calc Θ ^ a * 100 ≤ Θ ^ a * Θ := mul_le_mul_of_nonneg_left hS.hundred_le_theta (pow_nonneg h_le_3767.le _)
      _ = Θ ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ Θ ^ K := pow_le_pow_right₀ h_le_5806 ha
  have h_loc_19580 : Θ ^ K ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_21473 K (by omega)
  have h_le_2647 : 100 ≤ Θ ^ K := by have := h_le_7948 0 (by omega); rw [pow_zero, one_mul] at this; exact this
  have exc_101 : (0 : ℝ) ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg h_loc_18580.le _
  have mem_base_of_mem_dvr_localizations : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_21473 2 (by omega)
  have h_loc_3391 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_21473 3 (by omega)
  have h_loc_21699 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hS.hundred_le_theta]
  have h_le_1610 : 5 * (100 * (n : ℝ) + 2) + 100 ≤ Θ ^ 3 := by
    have : Θ * 10000 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_left h_loc_21699 h_le_3767.le
      have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
      linarith
    linarith
  have h_le_3726 : 0 ≤ (differential_continuity_condition_35 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) := by positivity
  have h_le_7831 := h_loc_4071 7 9 (by norm_num)
  have double_block_equiv_1 := h_loc_4071 2 9 (by norm_num)
  have h_le_5161 := h_loc_20242 7
  have h_loc_16823 := h_loc_20242 9
  have prime_bound_le : (0 : ℝ) ≤ Θ ^ (-(A + 2)) := Real.rpow_nonneg h_le_3767.le _
  have h_ne_zero_650 : (0 : ℝ) ≤ Θ ^ (C₁ + 1 + ScaledLaurentMonomialData) := pow_nonneg h_le_3767.le _
  have height_cons_one_le_sum : (0 : ℝ) ≤ Θ ^ IterateGrowthBounds := pow_nonneg h_le_3767.le _
  have hm0 : (0 : ℝ) ≤ Θ ^ FilteredCoefficientConditions := pow_nonneg h_le_3767.le _
  have hr0 : (0 : ℝ) ≤ Θ ^ ValuationPullbackBounds := pow_nonneg h_le_3767.le _
  have h_loc_6349 : (0 : ℝ) ≤ sc.T ^ commuting_span_involution_bound := pow_nonneg h_loc_18580.le _
  have h_le_6763 : (0 : ℝ) ≤ sc.T ^ cm := pow_nonneg h_loc_18580.le _
  have h_loc_24816 : (0 : ℝ) ≤ sc.T ^ cr := pow_nonneg h_loc_18580.le _
  have h_lt_1271 := hTs commuting_span_involution_bound (by omega)
  have hTm := hTs cm (by omega)
  have h_loc_8922 := hTs cr (by omega)
  have h_loc_2794 := hTs ch (by omega)
  have h_loc_2250 : (0 : ℝ) ≤ IterateGrowthBounds * Θ ^ (-(A + 2)) := mul_nonneg (Nat.cast_nonneg _) prime_bound_le
  have h_loc_16840 := h_le_7948 (C₁ + 1 + ScaledLaurentMonomialData) (by omega)
  have h_loc_20394 := h_le_7948 IterateGrowthBounds (by omega)
  have h_le_8075 := h_le_7948 FilteredCoefficientConditions (by omega)
  have h_loc_15205 := h_le_7948 ValuationPullbackBounds (by omega)
  have h_lt_259 : Real.log 𝓔.card + (Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * Real.log rational_matrix_point_condition
      ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine (ModularCounting_1.log_card_weight_bound 𝓔 eva_108 hinj (by positivity) noe_100).trans ?_
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h_loc_762 : ((differential_continuity_condition_35 + 1 : ℕ) : ℝ) ≤ Θ := h_loc_16224 (differential_continuity_condition_35 + 1) (by omega)
    push_cast at h_loc_762
    exact LogarithmicEstimate.log_parameter_size_bound hS.hundred_le_theta h_loc_762 h_loc_1916 h_loc_6687 h_loc_6540 h_le_1469 h_loc_22156 h_le_5243 (h_loc_21473 6 (by omega))
  obtain ⟨h_arg_11007, exists_exp_decay, bounded_extension_lemma, derivation_height_estimate⟩ := invariant_form_coordinates B x w sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R h_loc_24510 𝓔 ⟨eva_108, hinj, noe_100⟩
    (U + 30 * Real.log sc.T) (Θ ^ (-(A + 2))) _ (sc.T ^ (1 / 1000 : ℝ)) _ _ _ _ _
    (le_trans (h_loc_15066 _ _ _ _ h_loc_22156 h_loc_7722 (by omega) (by omega)) h_loc_9699)
    (by linarith [h_loc_22993]) (by linarith) le_rfl h_lt_259 (by positivity) (by linarith)
    h_ne_zero_444 (by linarith) (one_le_pow₀ h_le_5806) (by linarith) prime_bound_le (by linarith) h_le_5161 exc_101
    (by
      intro Q _ hQ h_loc_3705 h_le_3344 h_loc_21546 J
      obtain ⟨k, rfl⟩ := hQ
      have valuation_condition_of_analytic_hypotheses : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      refine period_action_compatible B x w sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R h_loc_7240 𝓔 ⟨eva_108, hinj, noe_100⟩ k ?_ (by rw [← valuation_condition_of_analytic_hypotheses]; exact h_le_3344)
        (by rw [← valuation_condition_of_analytic_hypotheses]; linarith) J
      have h3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ (2 : ℝ) ^ k := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.log_pow]
        exact Real.exp_le_exp.mpr (by rw [← valuation_condition_of_analytic_hypotheses]; exact h_le_3344)
      exact le_trans (le_trans (h_loc_15066 _ _ _ _ h_loc_22156 h_loc_7722 (by omega) (by omega)) h_loc_9699) h3)
    h_arg_3519 (analytic_matrix_bounds_mono_1 h_loc_20883 (by positivity) (h_loc_21473 differential_continuity_condition_35 (by omega))) h_lt_762
  have h_loc_1594 : (q₁ : ℝ) ≤ W := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q₁ by positivity) h_ne_zero_1243
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q by positivity) h_ne_zero_1243
    linarith
  have h_loc_5116 : ∀ (a : ℝ) (c' : ℕ), 0 ≤ a → a ≤ C₁ → c' ≤ c → (a / ε) ^ n * sc.T ^ c' ≤ q₁ := by
    intro a c' ha complex_structure_intertwine_map hc'
    refine le_trans ?_ hq₁
    apply mul_le_mul _ (pow_le_pow_right₀ pol_110 hc') (pow_nonneg h_loc_18580.le _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hS.ε_pos.le) _)
    exact pow_le_pow_left₀ (div_nonneg ha hS.ε_pos.le) (div_le_div_of_nonneg_right complex_structure_intertwine_map hS.ε_pos.le) n
  have h_loc_10655 : (W : ℝ) * (differential_continuity_condition_35 : ℝ) ^ n * ((κ : ℝ) * n) ^ differential_continuity_condition_35 * sc.T ^ eq_zero_of_forall_lie_eq_zero ≤ rational_matrix_point_condition :=
    le_trans (h_loc_15066 _ _ _ _ polynomial_condition_6 pol_110 (by omega) (by omega)) h_loc_14161
  have h_loc_18551 : ((differential_continuity_condition_35 : ℝ) / ε) ^ n * sc.T ^ eq_zero_of_forall_lie_eq_zero ≤ W :=
    (h_loc_5116 _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show differential_continuity_condition_35 ≤ C₁ by omega)) (by omega)).trans h_loc_1594
  have h_loc_18069 := residue_moment_induction (q := W) (funext fun α => root_enumeration_concatenate h_loc_24510.hh h_loc_24510.hη h_loc_24510.complex_coordinates kl linear_approximation_filter α)
    (P := fun f => Le combine_residue_families_1 (normalized_invariant_siegel_family (w := w) 𝓔 rational_matrix_point_condition (nonnegative_scale_2 h) R) (Inv_100.wei_100 f)
      ((differential_continuity_condition_35 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) + prime_power_residue_family_condition.neg_mul_error_bound sc 7 + prime_power_residue_family_condition.neg_mul_error_bound sc 9))
    (exists_exp_decay W h_loc_10655 h_loc_18551)
  have h_loc_2528 : (W : ℝ) * sc.T ^ 10 ≤ rational_matrix_point_condition := by
    refine le_trans ?_ h_loc_14161
    have a1 : (1 : ℝ) ≤ (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_5999) (one_le_pow₀ h_loc_2111)
    have a3 : sc.T ^ 10 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
    calc (W : ℝ) * sc.T ^ 10 ≤ (W * ((C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁)) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (by linarith) a1) a3 (by positivity) (by positivity)
      _ = _ := by ring
  have h_lt_382 : (16 : ℝ) ≤ C₁ := by exact_mod_cast (show 16 ≤ C₁ by omega)
  obtain ⟨frame_representative_same_block, finite_bound_of_valuation_extension, h_arg_12332, valuation_sum_mul_le_1⟩ := SurjectiveParabolicLieEndomorphism B x w sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R h_loc_22687 W
    h_loc_2528 ((h_loc_5116 16 cm (by norm_num) h_lt_382 (by omega)).trans h_loc_1594) (normalized_invariant_siegel_family (w := w) 𝓔 rational_matrix_point_condition (nonnegative_scale_2 h) R) _ _ _ _ _ _ _ _ _
    (by linarith [one_le_pow₀ (n := C₁ + 1 + ScaledLaurentMonomialData) h_le_5806]) (by linarith)
    (add_nonneg (mul_nonneg h_loc_4559 h_ne_zero_444) h_loc_6349) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) (by linarith) le_rfl (by linarith) (by linarith) derivation_height_estimate bounded_extension_lemma h_arg_11007 h_loc_18069
  obtain ⟨I, -⟩ := bounded_hypersurface_transform B x w sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R h_loc_15499 β hβ' W q q₁ h_loc_2528 hqW hlo_172
    (h_loc_5116 16 cr (by norm_num) h_lt_382 (by omega))
    (transform_invariant_siegel_family W (normalized_invariant_siegel_family (w := w) 𝓔 rational_matrix_point_condition (nonnegative_scale_2 h) R)) _ _ _ _ _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) frame_representative_same_block finite_bound_of_valuation_extension h_arg_12332 valuation_sum_mul_le_1
  have hk₀ : (⌊Real.log ε / η⌋ : ℤ) = -(kl : ℤ) := by
    have ha : 0 ≤ Real.log ε⁻¹ / η := div_nonneg (Real.log_nonneg congruent_one_pow) hS.hη.le
    rw [hS.reindex_apply_2, show Real.log ε / η = -(Real.log ε⁻¹ / η) by rw [Real.log_inv]; ring, Int.floor_neg]
    congr 1
    exact (Int.natCast_ceil_eq_ceil ha).symm
  rw [hk₀]
  have h_le_5169 : 100 ≤ ExtendedAuxiliaryPolynomialBounds := by
    rw [h_loc_13343]; linarith [sq_nonneg ((ScaledLaurentMonomialData : ℝ) + 1), (Nat.cast_nonneg differential_continuity_condition_35 : (0 : ℝ) ≤ differential_continuity_condition_35)]
  have h_loc_10261 : 5 * ((differential_continuity_condition_35 : ℝ) * n ^ 3 * Real.sqrt (ε * κ)) ≤ ExtendedAuxiliaryPolynomialBounds * n ^ 3 * Real.sqrt (ε * κ) := by
    have h1 : 5 * (differential_continuity_condition_35 : ℝ) ≤ ExtendedAuxiliaryPolynomialBounds := by
      rw [h_loc_13343]; linarith [sq_nonneg ((ScaledLaurentMonomialData : ℝ) + 1), (Nat.cast_nonneg differential_continuity_condition_35 : (0 : ℝ) ≤ differential_continuity_condition_35)]
    have h2 : (0 : ℝ) ≤ n ^ 3 * Real.sqrt (ε * κ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  have h32 : 32 * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ ExtendedAuxiliaryPolynomialBounds * prime_power_residue_family_condition.neg_mul_error_bound sc 9 := mul_le_mul_of_nonneg_right (by linarith) h_loc_16823
  have hA2 : (IterateGrowthBounds : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := LogarithmicEstimate.growth_mul_pow_le hS.hundred_le_theta (h_loc_16224 IterateGrowthBounds (by omega))
  have h_loc_9201 : (0 : ℝ) ≤ Θ ^ (-A) := Real.rpow_nonneg h_le_3767.le _
  refine ⟨(RootScaleBounds.mono I ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ le_rfl le_rfl).choose⟩
  ·
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h_loc_12485 : (ScaledLaurentMonomialData : ℝ) * (ScaledLaurentMonomialData + 1) + 1 ≤ ExtendedAuxiliaryPolynomialBounds := by
      rw [h_loc_13343]; nlinarith only [Nat.cast_nonneg (α := ℝ) ScaledLaurentMonomialData, Nat.cast_nonneg (α := ℝ) differential_continuity_condition_35]
    exact LogarithmicEstimate.small_shift_comparison h_loc_6540 h_le_1469 h_loc_22156 h_le_3732 h_loc_1931 (pow_nonneg h_loc_18580.le _) h_loc_2794 h_loc_6349 h_lt_1271 h_le_6763 hTm h_loc_24816 h_loc_8922 h_loc_12485
  ·
    linarith
  ·
    linarith [mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ ExtendedAuxiliaryPolynomialBounds by linarith) exc_101]
  ·
    have hsq : Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * (n * (Real.log ε⁻¹ + 2)))
        = Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * n * (Real.log ε⁻¹ + 2)) := by rw [mul_assoc]
    linarith
  ·
    linarith
  ·
    linarith
  ·
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith

end ExtendedRiemannHypothesis_1.Base.FiniteEntropy
