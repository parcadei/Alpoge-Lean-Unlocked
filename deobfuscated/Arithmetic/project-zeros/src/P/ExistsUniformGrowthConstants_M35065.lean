module
public import P.EqZeroOfGridVanishing_M91130
public import P.UltrascaleBoundsAnti_M01033
public import P.ResidueMomentInduction_M48589
public import P.ExistsUniformGrowthConstant_M05530
public import P.WeightedProductBound_M66799
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem exists_uniform_growth_constants (hH : com_125.galois_field_measure_condition) (hT : SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ h_arg_4863 : ℝ, 0 < h_arg_4863 ∧ ∀ PeriodGrowthBounds : ℝ,
    ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C₁ K c : ℕ, ∀ B : ℝ, ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ U : ℝ) (n κ kl linear_approximation_filter rational_matrix_point_condition R W N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → ModularScaleParameters ce C₁ c B x sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R → ε = (n : ℝ) ^ (-h_arg_4863) →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n → η ≤ x ^ (-h₀) → x ≤ Θ →
      (R : ℝ) ≤ nonnegative_scale_2 h * Θ ^ (C₁ + 1) → Real.log rational_matrix_point_condition ≤ PeriodGrowthBounds * n * Real.log n →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ rational_matrix_point_condition →
      (rational_matrix_point_condition : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
    Nonempty (RootScaleBounds w sc h η β n (Fin κ × Fin N) q q₁
        (root_enumeration_certificate η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (residue_configuration κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (residue_configuration κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (residue_configuration κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_arg_3977, hO⟩ := FiniteEntropy.modular_estimate_of_signed_pairing hH hT
  refine ⟨h_arg_3977, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨C, hC, hO⟩ := hO ce hce
  refine ⟨2 * C₀ + 8, by positivity, fun PeriodGrowthBounds => ?_⟩
  obtain ⟨C', hC', hM⟩ := FiniteEntropy.exists_uniform_growth_constant C₀ C PeriodGrowthBounds hC₀ hC
  refine ⟨C', hC', fun ϑ A theta_pos_1 => ?_⟩
  obtain ⟨C₁, K, c₁, hO⟩ := hO (max A 0)
  obtain ⟨c₀, hM⟩ := hM ϑ A theta_pos_1 K
  refine ⟨1, one_pos, C₁, K, max c₁ c₀, fun B => ?_⟩
  obtain ⟨x₁, hM⟩ := hM ce B
  refine ⟨max x₁ 10000, fun x w sc h η ε Θ U n κ kl linear_approximation_filter rational_matrix_point_condition R W N q q₁ _ _ hx hS hε hn₁ hn₂ hn₃ hn₄ hη le_theta_1 hR
    log_size_le hq₁ hq h_arg_13116 h_loc_14161 hY hU₁ hU₂ hN₁ hK₁ hK₂ => ?_⟩
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have h_le_4468 : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hε0 : 0 < ε := hS.ε_pos
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have hS₁ : ModularScaleParameters ce C₁ c₁ B x sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R := hS.mono hx0 le_rfl (le_max_left _ _)
  have h_loc_5334 : ModularScaleParameters ce C₁ c₀ B x sc h η ε Θ n κ kl linear_approximation_filter rational_matrix_point_condition R := hS.mono hx0 le_rfl (le_max_right _ _)
  have complex_coordinates : η ≤ 1 / 10000 := by
    rw [Real.rpow_neg_one] at hη
    calc η ≤ x⁻¹ := hη
      _ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_4468
  have h_mem_1130 : ((C₁ : ℝ) / ε) ^ n * sc.T ^ c₁ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (le_max_left _ _)) (by positivity)) hq₁
  have h_loc_10655 : (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c₁ ≤ rational_matrix_point_condition :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (le_max_left _ _)) (by positivity)) h_loc_14161
  have hY' : (rational_matrix_point_condition : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₁ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_7722 (le_max_left _ _)) (by positivity)) hY
  obtain ⟨I⟩ := hO B x w sc h η ε Θ U β n κ kl linear_approximation_filter rational_matrix_point_condition R W q q₁ hS₁ hx0 hβ hβ' complex_coordinates hR h_mem_1130 hq h_arg_13116 h_loc_10655 hY' hU₁ hU₂
  exact hM x w sc h η ε Θ U β n κ rational_matrix_point_condition N q q₁ hx₁ h_loc_5334.exists_normal_closure_valuations hε hS.kappa_eq_ceil_inv_sq hn₁ hn₂ hn₃ hn₄ le_theta_1 h_loc_5334.finite_family_condition_35 log_size_le hU₁ hU₂
    hN₁ hK₁ hK₂ I

end ExtendedRiemannHypothesis_1.Base
