module

public import P.ValuationComparisonOfLinearForms_M42529
public import P.AdjointInvariantProjector_M93831
public import P.SiegelScaleBounds_M04396
public import P.RationalBoxApproximation_M51188
public import P.PadicCoefficientPrecompEquiv_M65327
public import P.CombineResidueCoordinatesBijective_M07971
public import P.ExistsUniformPrimeThresholds_M88318
public import P.ResidueConditionMono_M52460
public import P.HeightLeRadiusAddError_M43701
public import P.SevenLeScale_M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteWeights_10

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

set_option maxHeartbeats 800000 in
theorem exists_weight_thresholds (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → RootEnumerationCertificate) (U : ℝ),
    FiniteScaleEstimates.UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : RationalBoxApproximation w sc h η P (fun _ => 2 ^ e) D R o ε,
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun α => (P α).concatenate_intervals h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ s' : RationalBoxApproximation w sc h η (fun p : Fin N × τ => P p.2) (fun _ => 2 ^ e) (N * D + h) (Θ ^ 5 * Real.sqrt N)
        (Real.sqrt N * o + 1 / sc.T) (ε + o₁ sc),
      s'.y = reindex_siegel_family N s.y ∧
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun p : Fin N × τ => (P p.2).concatenate_intervals h η) s'.y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cm, SurjectiveParabolicLieEndomorphism⟩ := ScaledFiltrationCompatibility.exists_uniform_modular_bound
  obtain ⟨h_arg_5780, finite_permutation_bound⟩ := FiniteScaleEstimates.root_enumeration_bound 0
  obtain ⟨h_arg_9433, weight_submonoid⟩ := ScaledFiltrationCompatibility.ultrascale_power_bounds_imp_estimate hH
  refine ⟨max (max h_arg_5780 h_arg_9433) cm, fun ce hce => ?_⟩
  obtain ⟨nat_matrix_to_real, h_arg_1134⟩ := finite_permutation_bound ce ((le_max_left _ _).trans ((le_max_left _ _).trans hce))
  obtain ⟨cS, h_arg_7017⟩ := weight_submonoid ce ((le_max_right _ _).trans ((le_max_left _ _).trans hce))
  have h_le_1069 : cm ≤ ce := (le_max_right _ _).trans hce
  refine ⟨max (max nat_matrix_to_real cS) (1000 * (cm + 200)), fun c hc => ?_⟩
  have hcR : nat_matrix_to_real ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have h_mem_621 : cS ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have h_le_8713 : 1000 * (cm + 200) ≤ c := (le_max_right _ _).trans hc
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_loc_9999 hlo_118 h_loc_5105 h_le_1001 h_le_8337 hε0 congruent_one_pow prime_bound_le hU s h_loc_20990
  have hst := hN.step
  have lie_weight_generator := hN.exists_normal_closure_valuations
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hst.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_20184 : 0 < η := hst.coeff_gap_sub_one
  have h_le_7144 : η ≤ 1 / 10000 := hst.error_le_inv_two_pow
  have h_le_1057 : sc.T ^ 7 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have hh : sc.T ^ c ≤ h := lie_weight_generator.scale_pow_le_2
  have h_loc_5650 : sc.T ≤ sc.T ^ 7 := by
    calc sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 7 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_3732 : 1 ≤ h := by linarith
  have log_height_linear_family : 0 < h := by linarith
  have h_le_3076 : sc.T ≤ h * sc.T := by nlinarith
  have h_le_6155 : h ≤ h * sc.T := by nlinarith
  have h_loc_7722 : 1 ≤ h * sc.T := by linarith
  have h_le_5646 : 0 < h * sc.T := by linarith
  have h_lt_325 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_6455 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 h_le_3076
  have h_le_8380 : Real.log (h * sc.T) ≤ Θ := hst.hT
  have h_lt_858 : Real.log sc.T ≤ Θ := h_le_6455.trans h_le_8380
  have h_le_5299 : h * sc.T ≤ (h * sc.T) ^ c := by
    calc h * sc.T = (h * sc.T) ^ 1 := (pow_one _).symm
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 (by omega)
  have hTY : sc.T ≤ sc.Y := by
    have h1 := lie_weight_generator.lower_scale_ge
    have h2 := RationalUltrascale.lower_scale_le_height sc
    linarith
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_le_7148 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_le_4024 : 2 ≤ Real.log sc.Y := h_le_7148.trans (Real.log_le_log adj_101 hTY)
  have hnn : sc.n = n := hN.n_eq
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.measure_eq_of_bound
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by linarith
  have hm : m ≤ sc.n := by
    have h1 : (m : ℝ) ≤ n := hN.nat_abs_le_level_bound
    rw [hnn]; exact_mod_cast h1
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_loc_332 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := by rw [hnn]; exact hN.log_growth_le
  have h_mem_895 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_621
  have h_loc_18206 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    mul_le_mul h_mem_895 h_le_6455 h_lt_325 (Nat.cast_nonneg c)
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.log_growth_bound_1
  have h_loc_18746 : (sc.n : ℝ) * 2 ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_le_4024 form_nonneg_of_mem
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ (cm + 200)) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul, mul_comm]
      exact (pow_le_pow_right₀ h_le_5806 h_le_8713).trans hst.pow_le
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_le_3767 _) _) h1
      (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg h_le_3767 _) (by norm_num)] at h2
    have e : ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) := by norm_num
    rwa [e] at h2
  have hsq : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt adj_101.le
  have h_le_5896 : (10 : ℝ) ≤ Real.sqrt sc.T := by nlinarith [Real.sqrt_nonneg sc.T]
  have hTs : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_2425 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 4 := by
    have h4 := mul_le_mul_of_nonneg_left h_le_5896 (Real.sqrt_nonneg sc.T)
    linarith
  have h_le_1350 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_loc_3391 : 10000 * Θ ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_le_1350 h_le_3767
    linarith
  have h_le_5678 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_loc_1336 : Θ ^ 3 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_loc_15676 : 10 * ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ^ 2 ≤ Θ ^ (cm + 200) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_le_5806 (by omega)
    push_cast at h1
    have h4 : 10 * Θ ≤ Θ ^ 2 := by nlinarith
    have h5 := mul_le_mul (h1.le.trans h2) h4 (by linarith) (pow_nonneg h_le_3767 _)
    linarith
  have h_le_4353 : 0 ≤ (cm : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) h_le_3767
  have h_loc_14575 : (Fintype.card τ : ℝ) ≤ 2 * Θ := hN.card_le
  have h_loc_10208 : (Fintype.card τ : ℝ) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_14575 h_le_3767
    have h2 := mul_le_mul_of_nonneg_left h_loc_7234 (sq_nonneg Θ)
    nlinarith [sq_nonneg Θ]
  have h_loc_23734 : (Fintype.card τ : ℝ) * Θ ≤ sc.T := by linarith
  have hRT : R ≤ sc.T / 2 := by linarith
  have h_le_3069 : Θ ^ 25 ≤ (N : ℝ) := hN.eight_le_level
  have h_loc_8450 : (1 : ℝ) ≤ Θ ^ 25 := one_le_pow₀ h_le_5806
  have hN1 : (1 : ℝ) ≤ N := h_loc_8450.trans h_le_3069
  have h_loc_1546 : 1 ≤ N := by exact_mod_cast hN1
  have h_loc_17465 : (N : ℝ) ≤ sc.T := hN.period_index_le_exp.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 2000 : ℝ) ≤ 1 by norm_num))
  have h_le_5811 : R ^ 2 ≤ N := by
    have h1 : R ^ 2 ≤ (Θ ^ 2) ^ 2 := pow_le_pow_left₀ hlo_118 h_loc_5105 2
    have h2 : (Θ ^ 2) ^ 2 ≤ Θ ^ 25 := by rw [← pow_mul]; exact pow_le_pow_right₀ h_le_5806 (by norm_num)
    linarith
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 10 ≤ sc.T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) h_loc_22210 5
  have h_le_613 : sc.T ^ 5 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_1306 : (10 : ℝ) ^ 10 ≤ h * sc.T := by linarith
  have h_le_7165 : N * D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left h_loc_1306 h_le_5646.le
    nlinarith
  have h_mem_2232 : D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := (le_mul_of_one_le_left hD0 hN1).trans h_le_7165
  have h_le_2539 : η⁻¹ ≤ Θ := hst.eta
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_le_7144 h3.le]
  have h_le_3975 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_le_306 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have val_151 : ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [matrix_sequence_bound_1.integer_scale]; exact Int.ceil_lt_add_one _
  have h_loc_5511 : Real.log 1.8 / η ≤ ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) := by rw [matrix_sequence_bound_1.integer_scale]; exact Int.le_ceil _
  have h_loc_9441 : ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right val_151 h_loc_20184
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_lt_380 : (0 : ℝ) < ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_le_3975 h_loc_20184) h_loc_5511
  have h_le_1442 : (0 : ℤ) ≤ matrix_sequence_bound_1.integer_scale η := by
    have : (0 : ℤ) < matrix_sequence_bound_1.integer_scale η := by exact_mod_cast h_lt_380
    omega
  have h_le_6272 : Real.exp (((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr h_loc_9441
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_le_274 : ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_loc_20184.le) (by linarith)
    linarith
  obtain ⟨exists_small_power_specialization, -, -, rat⟩ := h_arg_1134 c hcR Θ B x w sc h η n m τ M N e P (fun _ => e) U log_height_linear_family h_loc_20184 (by linarith) hN
  have h_mem_945 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have h_le_1000 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hn2 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    linarith
  have h_loc_24785 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_13516 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := h_loc_24785.trans h_loc_2425
  have sup := h_arg_7017 c h_mem_621 B x w sc h η m 0 (matrix_sequence_bound_1.integer_scale η) (3 * sc.n * Real.log sc.Y)
    (U - 10 * Real.log sc.T + 30 * Real.log sc.T) lie_weight_generator exists_small_power_specialization h_loc_20184 (by linarith) h_le_1442
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact lie_weight_generator.prime_estimate_identity)
    (h_le_6272.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm hlo h_loc_13516
  obtain ⟨α₀⟩ := hN.nonempty
  have hE : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ (2 : ℝ) ^ e := hN.growth_le_two_pow α₀
  have h_le_1207 : 3 * (sc.n : ℝ) * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := Real.log_le_log (mul_pos (pow_pos h_mem_1528 _) (pow_pos h_le_5646 _)) hE
    rw [Real.log_mul (pow_pos h_mem_1528 _).ne' (pow_pos h_le_5646 _).ne'] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_loc_9908 : (m : ℝ) * Real.log 5 ≤ sc.n * 4 :=
    (mul_le_mul_of_nonneg_right hm' h_le_1000).trans (mul_le_mul_of_nonneg_left h_mem_945 form_nonneg_of_mem)
  have h_loc_6987 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by linarith
  have hlq : Real.log (((2 ^ e : ℕ)) : ℝ) = e * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : (e : ℝ) * Real.log 2 ≤ Θ := hN.mul_log_two_le
  have h_loc_5331 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U := hN.hundred_le_u_of_scale_separation
  have lie_bracket_eq_zero_of_ne : sc.e ≤ (sc.T ^ cm)⁻¹ := by
    rw [lie_weight_generator.eval_fderiv_eq_sum]; exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_le_1069)
  have h_loc_6445 : specialized_height_data s.y ≤ R + o + 1 := (NonnegativeAverage.height_le_radius_add_error hlo_118 h_le_1001 s.rat).trans (by linarith)
  have hσ1 : 1 ≤ Fintype.card τ := Fintype.card_pos
  have h_le_2395 : 3 * sc.n * Real.log sc.Y + ((cm : ℝ) + 30) * Real.log sc.T ≤ U - 10 * Real.log sc.T := by
    have h1 := mul_le_mul_of_nonneg_left h_lt_858 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 40)
    linarith
  obtain ⟨s', h_exists_207, hab⟩ := SurjectiveParabolicLieEndomorphism (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0)
    (k₁ := matrix_sequence_bound_1.integer_scale η) (lo := 3 * sc.n * Real.log sc.Y) (U := U - 10 * Real.log sc.T)
    (zc := (m : ℝ) * Real.log 5 + cS * Real.log sc.T) (z := Θ) (σ := τ) (P := P) (q := fun _ => 2 ^ e)
    (D := D) (R := R) (o := o) (ε := ε) (S := (h * sc.T) ^ 2) (S₁ := sc.T) (hle_112 := 1 / sc.T) N
    (ν := R + o + 1) exists_small_power_specialization lie_bracket_eq_zero_of_ne sup hN.affine_relations
    (fun _ => by show _ ≤ Real.log (((2 ^ e : ℕ)) : ℝ); rw [hlq]; linarith)
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) ≤ Θ; rw [hlq]; exact hle) h_le_5806 h_loc_10208 rat hRT h_loc_23734 h_mem_2232
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) + _ ≤ _; rw [hlq]; linarith)
    h_le_2395 (by linarith) h_loc_24785 h_loc_1546 h_loc_17465 h_le_7165 h_le_5811 (by linarith) hσ1 s h_loc_6445
  have hD' : (N : ℝ) * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ N * D + h := by
    have h1 : Real.log ((h * sc.T) ^ 2) ≤ 2 * sc.T := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg adj_101.le 5)
    have h3 : sc.T ^ 5 * (2 * sc.T) ≤ sc.T ^ 7 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ sc.T by linarith) (pow_nonneg adj_101.le 6)
      linarith
    linarith
  have h_le_1058 : o ≤ 1 := h_le_8337.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
  have hk : 10 * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 := by
    have h1 : R + o + 1 + o + 1 ≤ Θ ^ 2 + 4 := by linarith
    have h2 := mul_le_mul h1 h_lt_858 h_lt_325 (by positivity)
    have abv_100 := mul_le_mul_of_nonneg_left h_le_1350 (pow_nonneg h_le_3767 3)
    linarith
  have hR' : 10 * Real.sqrt N * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (N : ℝ))
    linarith
  obtain ⟨s'', hs''⟩ := ScaledFiltrationCompatibility.RationalBoxApproximation.mono hD' hR' le_rfl le_rfl s'
  have hab' := hab δ h_loc_20990
  have log_104 : U - 10 * Real.log sc.T - 10 * Real.log sc.T = U - 20 * Real.log sc.T := by ring
  rw [log_104] at hab'
  refine ⟨s'', by rw [hs'', h_exists_207], ?_⟩
  rw [hs'']
  exact hab'

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteWeights_10
