module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.NegMulErrorBound_M48366

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.NonnegativeResidueBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private lemma rpow_neg_le_of_gap {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hab : b + 1 / 1000 ≤ a) :
    T ^ (-a) ≤ T ^ (-b) / 10 ^ 5 := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have h_loc_15676 : (10 : ℝ) ^ 5 ≤ T ^ (a - b) := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 5 = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow_of_exponent_le pol_110 (by linarith)
  have hsplit : T ^ (-a) = T ^ (-b) * (T ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101]
    ring_nf
  rw [hsplit, div_eq_mul_inv]
  gcongr

theorem ultrascale_sqrt_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {M P : ℕ} (hM : 1 ≤ M) (hP : 2 * P ≤ M)
    (h_loc_11725 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {t : ℝ≥0} (ht : sc.T ^ 10 ≤ (t : ℝ)) {δ o' x : ℝ} (ho' : 0 ≤ o')
    (hx : 0 ≤ x) :
    (δ * Real.sqrt M + prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt M + 20 * max o' (M * sc.e) + 100 / t +
        2 * (Real.sqrt P * (x / 2 + o₁ sc + 30 / t) + M * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 30 / t)) +
        prime_power_residue_family_condition.neg_mul_error_bound sc 3 * Real.sqrt M + 10 / t) / Real.sqrt M + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤
      δ + 100 * o' + 2 * o₁ sc + 100 / t + x := by
  obtain ⟨continuous_matrix_eq_2, -, he⟩ := hT
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  set o := o₁ sc with h_arg_4391
  set s := Real.sqrt (M : ℝ) with h_arg_579
  set p := Real.sqrt (P : ℝ) with h_loc_5588
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : 1 ≤ s := by rw [h_arg_579]; exact Real.one_le_sqrt.mpr hM1
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt (by positivity)
  have hpp : p * p = P := Real.mul_self_sqrt (by positivity)
  have h_loc_14038 : 2 * (P : ℝ) ≤ M := by exact_mod_cast hP
  have h_mem_1607 : s ≤ M := by nlinarith
  have hp2 : 2 * p ≤ 1.42 * s := by nlinarith
  have hps : p ≤ s := by linarith
  have h_le_1001 : 0 < o := by rw [h_arg_4391, o₁, prime_power_residue_family_condition.neg_mul_error_bound]; exact Real.rpow_pos_of_pos adj_101 _
  have h_ne_zero_1243 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have exc_101 : (0 : ℝ) < t := lt_of_lt_of_le h_ne_zero_1243 ht
  have ho : o = sc.T ^ (-(1 / 243 : ℝ)) := by rw [h_arg_4391, o₁, prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have number_field_polynomial_4 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have double_block_equiv_1 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have specialize_rename_eq_aeval : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have shifted_commutator_sandwich_eq_zero : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ o / 10 ^ 5 := by rw [number_field_polynomial_4, ho]; exact rpow_neg_le_of_gap continuous_matrix_eq_2 (by norm_num)
  have mul_106 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ o / 10 ^ 5 := by rw [double_block_equiv_1, ho]; exact rpow_neg_le_of_gap continuous_matrix_eq_2 (by norm_num)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ o / 10 ^ 5 := by rw [specialize_rename_eq_aeval, ho]; exact rpow_neg_le_of_gap continuous_matrix_eq_2 (by norm_num)
  have h_le_2124 : M * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
          rw [number_field_polynomial_4]; gcongr
      _ = sc.T ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add adj_101]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact rpow_neg_le_of_gap continuous_matrix_eq_2 (by norm_num)
  have h_le_4582 : M * sc.e ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) :=
          (mul_le_mul_of_nonneg_left he (by positivity)).trans
            (mul_le_mul_of_nonneg_right h_loc_11725 (Real.rpow_nonneg adj_101.le _))
      _ = sc.T ^ (-(20 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add adj_101]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact rpow_neg_le_of_gap continuous_matrix_eq_2 (by norm_num)
  have h_loc_38 : M / (t : ℝ) ≤ o / 10 ^ 5 := by
    have hti : (1 : ℝ) / t ≤ sc.T ^ (-(10 : ℝ)) := by
      have hlo_156 : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
      rw [Real.rpow_neg adj_101.le, hlo_156, one_div]
      exact inv_anti₀ h_ne_zero_1243 ht
    calc (M : ℝ) / t = M * (1 / t) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(10 : ℝ)) := by gcongr
      _ = sc.T ^ (-(10 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add adj_101]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact rpow_neg_le_of_gap continuous_matrix_eq_2 (by norm_num)
  have hu : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr exc_101.le
  have h_loc_23195 : (M : ℝ) * (t : ℝ)⁻¹ ≤ o / 10 ^ 5 := by rw [← div_eq_mul_inv]; exact h_loc_38
  have f1 : (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hM1
  have f2 : p * (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hps.trans h_mem_1607) hu
  have map_ring_bifiltration_exp_mul_exp : (t : ℝ)⁻¹ ≤ s * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hs1
  have lie_bracket_matrix_intertwine : p * x ≤ s * x := mul_le_mul_of_nonneg_right hps hx
  have bracket_eq_zero_of_fixed : 2 * p * o ≤ 1.42 * s * o := mul_le_mul_of_nonneg_right hp2 h_le_1001.le
  have bracket_map_of_fixed_vector : o ≤ s * o := le_mul_of_one_le_left h_le_1001.le hs1
  have trace_matrix_mul_vec_eq_zero : o' ≤ s * o' := le_mul_of_one_le_left ho' hs1
  have measure_bound_at_eight : 0 ≤ s * o' := mul_nonneg hs0.le ho'
  have g1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero hs0.le
  have g2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right mul_106 hs0.le
  have lift_compatibility_of_intertwining : prime_power_residue_family_condition.neg_mul_error_bound sc 3 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection hs0.le
  have hmax : max o' (M * sc.e) ≤ o' + o / 10 ^ 5 :=
    max_le (by linarith [h_le_1001]) (by linarith [h_le_4582])
  rw [div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at h_le_2124 g1 g2 lift_compatibility_of_intertwining hmax
  linarith [h_le_2124, g1, g2, lift_compatibility_of_intertwining, hmax, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight, h_loc_23195]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.NonnegativeResidueBounds
