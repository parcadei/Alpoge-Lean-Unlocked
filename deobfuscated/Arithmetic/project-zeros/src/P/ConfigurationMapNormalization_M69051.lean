module

public import P.ConfigurationMapNormalization_M45367

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogExpBounds_1.AdjointInvariantProjector

set_option maxHeartbeats 800000 in
theorem configuration_map_normalization (C₀ T h Θ Λ r M L R admissible_parameter_pair o S σ ϖ : ℝ) (K : ℕ) (D ch finset_spec valuation_filtration_piece DualDerivationBasis integral_weight_condition is_compatible_embedding option_elim_comp_1 ν : ℝ) (h_loc_6184 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (theta_pow_le_scale_1 : Θ ^ (10000 * K) ≤ T) (h_loc_2794 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_loc_16353 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_loc_20499 : M ≤ Θ) (coefficient_norm_4 : 1 ≤ L) (h_lt_858 : L ≤ Θ)
    (h_le_5079 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ admissible_parameter_pair)
    (h_loc_10765 : admissible_parameter_pair ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_le_1058 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (h_loc_6959 : σ = Real.sqrt (M * L) + 1) (h_loc_18920 : ϖ = 2 / 5 * h)
    (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (h_ne_zero_1265 : 0 ≤ ch) (h_arg_2926 : ch ≤ (r + 1) ^ 2) (h_le_1001 : 0 ≤ o) (h_loc_5653 : 0 ≤ finset_spec)
    (h_loc_14326 : finset_spec ≤ R + o) (h_loc_14241 : valuation_filtration_piece = (r + 1) ^ 2 * (R + T⁻¹))
    (h_loc_3052 : DualDerivationBasis = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S)
    (h_loc_9872 : integral_weight_condition = valuation_filtration_piece + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2)
    (h_loc_9556 : is_compatible_embedding = DualDerivationBasis + (r + 2) * T ^ 6 * Real.log S)
    (h_loc_225 : option_elim_comp_1 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) (h_mem_1821 : ν = Real.sqrt (r ^ 3) * finset_spec) :
    ∃ Q u X Y : ℝ, PointedSubmoduleFlow.logarithmic_scale_conditions C₀ T h Θ Λ r M L R admissible_parameter_pair o S σ ϖ K Q u X Y ∧
      (r + 1 ≤ Q) ∧ (r + 2 ≤ Q) ∧ ((r + 1) ^ 2 ≤ Q ^ 2) ∧ (T ^ 6 * Real.log S ≤ 3 * Q * Y) ∧
      (0 ≤ T ^ 6 * Real.log S) ∧ ((r + 1) ^ 2 * (R + 1) ≤ T) ∧
      ((r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧ (0 ≤ valuation_filtration_piece) ∧
      (0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹))) ∧
      (20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3) ∧ (valuation_filtration_piece ≤ 2 * Q ^ 3) ∧ (0 ≤ integral_weight_condition) ∧
      (integral_weight_condition ≤ Q ^ 4) ∧ (0 ≤ is_compatible_embedding) ∧ (is_compatible_embedding ≤ Q ^ 4 * Y) ∧ (is_compatible_embedding ≤ S / 10 ^ 9) ∧ (0 ≤ option_elim_comp_1) ∧
      (option_elim_comp_1 ≤ 5 * Q ^ 2 * u⁻¹) ∧ (option_elim_comp_1 ≤ 1) ∧ (ϖ * (4 * integral_weight_condition + 4 * option_elim_comp_1 + 2) + 4 ≤ admissible_parameter_pair) ∧
      (admissible_parameter_pair / ϖ + 4 * integral_weight_condition + 4 * option_elim_comp_1 + 10 ≤ T) ∧ (0 ≤ ν) ∧ (finset_spec ≤ 2 * Q) ∧ (ν ≤ 2 * Q ^ 3) ∧
      (ν + option_elim_comp_1 + 1 ≤ 3 * Q ^ 3) ∧ (0 ≤ ν + option_elim_comp_1 + 1) ∧ (ϖ * (ν + option_elim_comp_1 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y) ∧
      (10 * is_compatible_embedding + ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S ≤ Q ^ 7 * Y) ∧
      (0 ≤ 10 * is_compatible_embedding + ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S) ∧
      (C₀ * (10 * is_compatible_embedding + ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) := by
  obtain ⟨Q, u, X, Y, hA⟩ := PointedSubmoduleFlow.configuration_map_normalization C₀ T h Θ Λ r M L R admissible_parameter_pair o S σ ϖ K h_loc_6184 hC₀ hT hΘ theta_pow_le_scale_1 h_loc_2794 hΛ h_loc_16353 hr hrM h_loc_20499 coefficient_norm_4 h_lt_858 h_le_5079 h_loc_10765 hR h_le_1058 hSd h_loc_6959 h_loc_18920
  refine ⟨Q, u, X, Y, hA, ?_⟩
  unfold PointedSubmoduleFlow.logarithmic_scale_conditions at hA
  obtain ⟨h_loc_7783, hud, h_mem_1673, h_le_8416, hK, h_le_5806, adj_101, pol_110, hr0, analytic_geometry, h_le_1350, h_le_5342, h_ne_zero_368, h_loc_3705, h_le_6611, hQp,
      h_mem_608, hQs, h_le_2982, h_le_4801, log_height_linear_family, h_le_3732, exc_101, mem_base_of_mem_dvr_localizations, h_ne_zero_1094, h_le_5519, h_le_3822, h_loc_19816, h_loc_4779, hlo_148, h_loc_13274,
      hu0, h_loc_16678, hu1, h_loc_1774, h_lt_697, h_ne_zero_489, h_le_8820, htu, polynomial_bound_of_arithmetic_point, h_loc_10575, h_loc_6133, h_le_6777, h_loc_7722, h_loc_4601, h_mem_1551,
      h_le_6483, h_le_736, h_le_3894, h_le_3636, hs0, det_eq_weight_two_minor, hs1, h_loc_25162, hσ1, h_loc_22762, h_loc_23734, homogeneous_pred, h_le_1332, h_le_5848, h_le_6593,
      h_le_8384, rea_104, h_le_4321, h_le_4278, h_le_4910, matrix_submodule_condition_23, h_le_5854, h_loc_16196, h_le_797, h_le_3074, h_le_1387, h_le_8160, h_le_4319, h_le_3326,
      h_le_1627, h_lt_1339, h_le_6473, h_le_4031, hlo_128, h_le_4741, h_le_1922, h_loc_14173, matrix_submodule_eq, h_le_798, h_mem_1528, h_le_7495, h_le_8285, h_le_5879,
      h_le_6454, hS, contains_special_linear_2, hTS, h_le_2992, h_le_889, h_le_2915⟩ := hA
  have h_le_2668 : r + 1 ≤ Q := by linarith
  have h_le_7049 : r + 2 ≤ Q := by linarith
  have h_le_2897 : (r + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) h_le_2668 2
  have h_le_3594 : T ^ 6 * Real.log S ≤ 3 * Q * Y := by
    linarith [mul_le_mul_of_nonneg_left h_le_736 matrix_submodule_eq.le,
      mul_le_mul_of_nonneg_left h_le_8285 (by linarith : (0 : ℝ) ≤ 3 * Q)]
  have h_le_3459 : 0 ≤ T ^ 6 * Real.log S := mul_nonneg matrix_submodule_eq.le h_le_6483
  have congruence_polynomial_substitution : (r + 1) ^ 2 * (R + 1) ≤ T := by
    calc (r + 1) ^ 2 * (R + 1) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul h_le_2897 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
      _ ≤ Q ^ 4 := hQs 3 2 (by norm_num)
      _ ≤ T := hQp 4 (by norm_num)
  have h_le_6812 : (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    have e1 : D + T ^ 6 * Real.log S ≤ 4 * Q * Y := by
      linarith [mul_le_mul_of_nonneg_right h_loc_3705 h_mem_1528]
    calc (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ Q ^ 2 * (4 * Q * Y) :=
          mul_le_mul h_le_2897 e1 (add_nonneg hD0 h_le_3459) (sq_nonneg Q)
      _ = 4 * Q ^ 3 * Y := by ring
      _ ≤ Q ^ 11 * Y :=
          mul_le_mul_of_nonneg_right ((hQs 3 4 (by norm_num)).trans (h_mem_608 4 11 (by norm_num))) h_mem_1528
      _ ≤ S / 10 ^ 9 := contains_special_linear_2
  have h_le_3319 : 0 ≤ valuation_filtration_piece := by rw [h_loc_14241]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have h_le_7066 : 0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_le_5707 : 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3 := by
    have a1 : (r + 1) * σ ≤ Q * Q := mul_le_mul h_le_2668 h_loc_22762 (by linarith) h_ne_zero_368.le
    have a2 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ Q * Q * Q :=
      mul_le_mul a1 h_le_8384 (by linarith) (mul_pos h_ne_zero_368 h_ne_zero_368).le
    linarith
  have h_le_4578 : valuation_filtration_piece ≤ 2 * Q ^ 3 := by
    rw [h_loc_14241]
    calc (r + 1) ^ 2 * (R + T⁻¹) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul h_le_2897 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have h_loc_6621 : 0 ≤ integral_weight_condition := by rw [h_loc_9872]; linarith
  have h_le_6993 : integral_weight_condition ≤ Q ^ 4 := by
    rw [h_loc_9872]
    have evr_100 : 23 * Q ^ 3 ≤ Q ^ 4 := hQs 3 23 (by norm_num)
    have blm_100 : Q ≤ Q ^ 3 := le_self_pow₀ h_loc_3705 (by norm_num)
    linarith
  have h_loc_8380 : 0 ≤ is_compatible_embedding := by
    rw [h_loc_9556, h_loc_3052]
    have := mul_nonneg h_ne_zero_1265 hD0
    have := mul_nonneg (sq_nonneg (r + 1)) h_le_3459
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r + 2) h_le_3459
    linarith
  have h_le_1142 : is_compatible_embedding ≤ Q ^ 4 * Y := by
    rw [h_loc_9556, h_loc_3052]
    have d1 : ch * D ≤ Q ^ 2 * Y := mul_le_mul (h_arg_2926.trans h_le_2897) (hD1.trans h_le_7495) hD0 (sq_nonneg Q)
    have d2 : (r + 1) ^ 2 * (T ^ 6 * Real.log S) ≤ Q ^ 2 * (3 * Q * Y) :=
      mul_le_mul h_le_2897 h_le_3594 h_le_3459 (sq_nonneg Q)
    have d3 : (r + 2) * (T ^ 6 * Real.log S) ≤ Q * (3 * Q * Y) := mul_le_mul h_le_7049 h_le_3594 h_le_3459 h_ne_zero_368.le
    have analytic_complexity_bound : Q ^ 2 * Y ≤ Q ^ 3 * Y := mul_le_mul_of_nonneg_right (h_mem_608 2 3 (by norm_num)) h_mem_1528
    have valuation_bound_of_zero_free_polydisc : 7 * Q ^ 3 * Y ≤ Q ^ 4 * Y := mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) h_mem_1528
    linarith
  have h_le_6034 : is_compatible_embedding ≤ S / 10 ^ 9 :=
    calc is_compatible_embedding ≤ Q ^ 4 * Y := h_le_1142
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (h_mem_608 4 11 (by norm_num)) h_mem_1528
      _ ≤ S / 10 ^ 9 := contains_special_linear_2
  have h_le_5998 : 0 ≤ option_elim_comp_1 := by
    rw [h_loc_225]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (by linarith) exc_101.le)
  have h_le_2387 : option_elim_comp_1 ≤ 5 * Q ^ 2 * u⁻¹ := by
    rw [h_loc_225]
    have def_101 : (r + 1) ^ 2 * (o + T⁻¹) ≤ Q ^ 2 * (2 * u⁻¹) :=
      mul_le_mul h_le_2897 (by linarith) (by linarith) (sq_nonneg Q)
    have ist_100 : (2 * r + r + 3) * T⁻¹ ≤ (3 * Q) * u⁻¹ := mul_le_mul (by linarith) htu exc_101.le (by linarith)
    have matrix_criterion_of_valuation_reduction : Q * u⁻¹ ≤ Q ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right (le_self_pow₀ h_loc_3705 (by norm_num)) h_lt_697.le
    linarith
  have h_le_3390 : option_elim_comp_1 ≤ 1 := by
    have := h_loc_6133 3 (by norm_num)
    have h5 : 5 * Q ^ 2 * u⁻¹ ≤ Q ^ 3 * u⁻¹ := mul_le_mul_of_nonneg_right (hQs 2 5 (by norm_num)) h_lt_697.le
    linarith
  have h_le_3659 : ϖ * (4 * integral_weight_condition + 4 * option_elim_comp_1 + 2) + 4 ≤ admissible_parameter_pair := by
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have p2 : valuation_filtration_piece ≤ 4 * r ^ 2 * (R + 1) := by
      rw [h_loc_14241]; exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    have projection_eq_of_bracket_eq_zero : (r + 1) * σ ≤ (2 * r) * (2 * Real.sqrt (M * L)) :=
      mul_le_mul (by linarith) (by rw [h_loc_6959]; linarith) (by linarith) (by linarith)
    have transpose_mul_form_eq_form_mul : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤
        (2 * r) * (2 * Real.sqrt (M * L)) * (3 * Real.log T) :=
      mul_le_mul projection_eq_of_bracket_eq_zero (by rw [homogeneous_pred]; linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have closed_pair_orbit_bound : r * (Real.sqrt (M * L) * Real.log T) ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) :=
      mul_le_mul_of_nonneg_right h_le_4321 h_le_4278
    have mul_vec_mem : r ^ 2 ≤ r ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
    have meromorphic_data : 1000 * (r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ≤ X := by
      rw [h_mem_1673]
      linarith [mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)
        (by linarith : (0 : ℝ) ≤ R + Real.sqrt (M * L) * Real.log T))]
    have h_loc_6805 : 0 ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) := mul_nonneg (sq_nonneg r) h_le_4278
    have q : 4 * integral_weight_condition + 4 * option_elim_comp_1 + 2 + 4 * (1 / ϖ) ≤ X := by
      rw [h_loc_9872]; linarith
    have := mul_le_mul_of_nonneg_left q h_ne_zero_1094.le
    linarith
  have h_le_8501 : admissible_parameter_pair / ϖ + 4 * integral_weight_condition + 4 * option_elim_comp_1 + 10 ≤ T := by
    have a1 : Q ≤ Q ^ 4 := le_self_pow₀ h_loc_3705 (by norm_num)
    have a2 : 6 * Q ^ 4 ≤ Q ^ 5 := hQs 4 6 (by norm_num)
    have a3 := hQp 5 (by norm_num)
    linarith
  have h_le_5213 : 0 ≤ ν := by rw [h_mem_1821]; exact mul_nonneg (Real.sqrt_nonneg _) h_loc_5653
  have h_le_5741 : finset_spec ≤ 2 * Q := by linarith
  have h_loc_18834 : ν ≤ 2 * Q ^ 3 := by
    rw [h_mem_1821, hlo_128]
    calc r * Real.sqrt r * finset_spec ≤ Q ^ 2 * (2 * Q) := mul_le_mul h_le_1922 h_le_5741 h_loc_5653 (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have h_loc_4149 : ν + option_elim_comp_1 + 1 ≤ 3 * Q ^ 3 := by
    have := le_self_pow₀ h_loc_3705 (by norm_num : 3 ≠ 0); linarith
  have h_le_8425 : 0 ≤ ν + option_elim_comp_1 + 1 := by linarith
  have polynomial_condition_6 : ϖ * (ν + option_elim_comp_1 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y := by
    have a1 : (ν + option_elim_comp_1 + 1) ^ 2 ≤ (3 * Q ^ 3) ^ 2 := pow_le_pow_left₀ h_le_8425 h_loc_4149 2
    have a2 : ϖ * (ν + option_elim_comp_1 + 1) ^ 2 ≤ Y * (3 * Q ^ 3) ^ 2 :=
      mul_le_mul (h_le_5519.trans h_le_5879) a1 (sq_nonneg _) h_mem_1528
    linarith
  have hW : 10 * is_compatible_embedding + ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S ≤
      Q ^ 7 * Y := by
    have a1 : Q ^ 4 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (h_mem_608 4 6 (by norm_num)) h_mem_1528
    have a2 : Q ^ 2 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (h_mem_608 2 6 (by norm_num)) h_mem_1528
    have a3 : Q * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (le_self_pow₀ h_loc_3705 (by norm_num)) h_mem_1528
    have le_one_sub_inv_mul : 25 * Q ^ 6 * Y ≤ Q ^ 7 * Y := mul_le_mul_of_nonneg_right (hQs 6 25 (by norm_num)) h_mem_1528
    have iterate_two_pow_le_ack : Q ^ 2 ≤ Q ^ 2 * Y := le_mul_of_one_le_right (sq_nonneg Q) h_le_6454
    linarith
  have h_ne_zero_699 : 0 ≤ 10 * is_compatible_embedding + ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S := by
    have := mul_nonneg h_ne_zero_1094.le (sq_nonneg (ν + option_elim_comp_1 + 1)); linarith
  have h_loc_12745 : C₀ * (10 * is_compatible_embedding + ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ +
      T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    calc _ ≤ Q * (Q ^ 7 * Y) := mul_le_mul h_le_5854 hW h_ne_zero_699 h_ne_zero_368.le
      _ = Q ^ 8 * Y := by ring
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (h_mem_608 8 11 (by norm_num)) h_mem_1528
      _ ≤ S / 10 ^ 9 := contains_special_linear_2
  exact ⟨h_le_2668, h_le_7049, h_le_2897, h_le_3594, h_le_3459, congruence_polynomial_substitution, h_le_6812, h_le_3319, h_le_7066, h_le_5707, h_le_4578, h_loc_6621, h_le_6993,
    h_loc_8380, h_le_1142, h_le_6034, h_le_5998, h_le_2387, h_le_3390, h_le_3659, h_le_8501, h_le_5213, h_le_5741, h_loc_18834, h_loc_4149, h_le_8425, polynomial_condition_6, hW,
    h_ne_zero_699, h_loc_12745⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogExpBounds_1.AdjointInvariantProjector
