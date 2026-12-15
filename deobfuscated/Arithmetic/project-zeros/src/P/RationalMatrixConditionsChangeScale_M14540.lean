module

public import P.RationalMatrixAlgebraConditions_M91135

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ScaledLogFiltration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem complex_realization_mono_1 {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.complex_realization_condition Y ζ) (hζ : ζ ≤ ζ') : ω.complex_realization_condition Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)

theorem rational_matrix_conditions_change_scale {c c' : ℕ} (hc : 2 * c' + 10 ≤ c) {Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ}
    (hE : RationalMatrixAlgebraConditions c Θ sc h η M) {t : ℝ≥0} (ht : sc.T ^ c ≤ (t : ℝ)) (h_loc_3150 : (t : ℝ) ≤ h) :
    RationalMatrixAlgebraConditions c' Θ sc h η M ∧ sc.T ^ c' ≤ (t : ℝ) ∧ ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ ∧
      sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ^ 10 ≤ (t : ℝ) ∧ 1 ≤ t := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.exists_small_power_specialization.1
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hcc : c' ≤ c := by omega
  have hlo_156 : 10 ≤ c := by omega
  have hme_102 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hcc
  have h_le_6305 : 1 ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_3732 : 1 ≤ h := h_le_6305.trans hE.cubic_splitting_bound
  have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have continuous_matrix_eq : 1 ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have hΘ : 1 ≤ Θ := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      have h_le_3293 : (3 : ℝ) ≤ sc.T :=
        le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT
      exact le_of_lt (lt_of_lt_of_le (he.trans (by norm_num)) h_le_3293)
    have exh_100 : (1 : ℝ) ≤ Real.log sc.T :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
    exact exh_100.trans hE.scaled_log_sq_le
  have h_le_2067 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hme_102
  have hcR : -(c : ℝ) ≤ -(c' : ℝ) := by
    have : (c' : ℝ) ≤ c := by exact_mod_cast hcc
    linarith
  have h_le_4956 : RationalMatrixAlgebraConditions c' Θ sc h η M :=
    { exists_small_power_specialization := hE.exists_small_power_specialization
      linear_count_le_log_cube := hE.linear_count_le_log_cube.trans h_le_2067
      prime_estimate_identity := hE.prime_estimate_identity
      lower_scale_ge := (pow_le_pow_right₀ h_loc_16353 hcc).trans hE.lower_scale_ge
      bound_trans_eq := (pow_le_pow_right₀ h_loc_16353 hcc).trans hE.bound_trans_eq
      valuation_identity := hE.valuation_identity
      thin := complex_realization_mono_1 hE.thin h_le_2067
      scale_bounds_1 := hE.scale_bounds_1
      bound_eq_trans := (pow_le_pow_right₀ h_loc_16353 hcc).trans hE.bound_eq_trans
      power_le_tensor_height := (pow_le_pow_right₀ hΘ hcc).trans hE.power_le_tensor_height
      cubic_splitting_bound := hme_102.trans hE.cubic_splitting_bound
      step_bound := hE.step_bound
      inv_sq_pos := hE.inv_sq_pos
      scale_eq_4 := hE.scale_eq_4.trans (Real.rpow_le_rpow_of_exponent_le hΘ hcR)
      scaled_log_sq_le := hE.scaled_log_sq_le
      log_scale_bound_1 := hE.log_scale_bound_1
      log_scale_1 := hE.log_scale_1
      log_bound_6 := hE.log_bound_6
      power_bound := (pow_le_pow_right₀ continuous_matrix_eq hcc).trans hE.power_bound }
  refine ⟨h_le_4956, hme_102.trans ht, ?_, hE.linear_count_le_log_cube.trans h_le_2067, (pow_le_pow_right₀ pol_110 hlo_156).trans ht, ?_⟩
  · have exc_101 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have adj_101 : (0 : ℝ) ≤ sc.T := zero_le_one.trans pol_110
    have hne_106 : (0 : ℝ) ≤ sc.G := zero_le_one.trans continuous_matrix_eq
    have hm1 : 1 ≤ max (h * sc.T) sc.G := h_loc_16353.trans (le_max_left _ _)
    have height_bound_prod : (t : ℝ) * sc.G * sc.T ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
      calc (t : ℝ) * sc.G * sc.T = ((t : ℝ) * sc.T) * sc.G := by ring
        _ ≤ (h * sc.T) * sc.G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_3150 adj_101) hne_106
        _ ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) hne_106 (zero_le_one.trans hm1)
    have ten_101 : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ max (h * sc.T) sc.G ^ c :=
      calc ((t : ℝ) * sc.G * sc.T) ^ c'
          ≤ (max (h * sc.T) sc.G * max (h * sc.T) sc.G) ^ c' :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg exc_101 hne_106) adj_101) height_bound_prod c'
        _ = max (h * sc.T) sc.G ^ (2 * c') := by rw [← sq, ← pow_mul]
        _ ≤ max (h * sc.T) sc.G ^ c := pow_le_pow_right₀ hm1 (by omega)
    refine ten_101.trans ?_
    rcases max_cases (h * sc.T) sc.G with ⟨h_le_8669, _⟩ | ⟨h_le_8669, _⟩
    · rw [h_le_8669]; exact hE.bound_trans_eq
    · rw [h_le_8669]; exact hE.power_bound
  · have h1t : (1 : ℝ) ≤ t := h_le_6305.trans ht
    exact_mod_cast h1t

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ScaledLogFiltration
