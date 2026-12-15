module

public import P.SquareCornerBounds_M08298
public import P.ConfigurationMapNormalization_M69051

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogExpBounds_1

set_option maxHeartbeats 800000 in
theorem absolute_value_extension_estimate (C₀ T h Θ Λ r M L R D o admissible_parameter_pair finset_spec ch : ℝ) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (theta_pow_le_scale_1 : Θ ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ T) (h_loc_2794 : T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ h)
    (hΛ : (h * T) ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ Λ) (h_loc_16353 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r)
    (hrM : r + 1 ≤ M) (h_loc_20499 : M ≤ Θ) (coefficient_norm_4 : 1 ≤ L) (h_lt_858 : L ≤ Θ)
    (h_le_5079 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ admissible_parameter_pair)
    (h_loc_10765 : admissible_parameter_pair ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hR : 1 ≤ R) (h_le_1001 : 0 ≤ o)
    (h_le_1058 : o ≤ T ^ (-(6 / 10 : ℝ))) (h_loc_5653 : 0 ≤ finset_spec) (h_loc_14326 : finset_spec ≤ R + o) (h_ne_zero_1265 : 0 ≤ ch) (h_arg_2926 : ch ≤ (r + 1) ^ 2) :
    let S := (h * T) ^ 3
    let σ := Real.sqrt (M * L) + 1
    let valuation_filtration_piece := (r + 1) ^ 2 * (R + T⁻¹)
    let DualDerivationBasis := ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S
    let integral_weight_condition := valuation_filtration_piece + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2
    let is_compatible_embedding := DualDerivationBasis + (r + 2) * T ^ 6 * Real.log S
    let option_elim_comp_1 := (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹
    let ν := Real.sqrt (r ^ 3) * finset_spec
    let ϖ := 2 / 5 * h
    let h_loc_13531 := 3 * (admissible_parameter_pair / ϖ) + C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ)
    let h_loc_19627 := 10 * is_compatible_embedding + C₀ * (ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S)
    (0 < h ∧ 100 ≤ S ∧ 10 ^ 9 ≤ T ∧ T ≤ S ∧ T ^ 8 ≤ S ∧ 1 / T ≤ T⁻¹ ∧ T⁻¹ ≤ 1 ∧ S ^ 140 ≤ Λ) ∧
    ((r + 1) ^ 2 * (R + 1) ≤ T ∧ (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    (r ≤ T ∧ 1 ≤ σ ∧ σ ≤ T ∧ M * L ≤ σ ^ 2 ∧ integral_weight_condition ≤ T ∧ is_compatible_embedding ≤ S / 10 ^ 9) ∧
    (1 ≤ ϖ ∧ 0 ≤ integral_weight_condition ∧ 0 ≤ option_elim_comp_1 ∧ 0 ≤ is_compatible_embedding ∧ ϖ * (4 * integral_weight_condition + 4 * option_elim_comp_1 + 2) + 4 ≤ admissible_parameter_pair ∧
      admissible_parameter_pair / ϖ + 4 * integral_weight_condition + 4 * option_elim_comp_1 + 10 ≤ T ∧
      C₀ * (10 * is_compatible_embedding + ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ ≤ T ∧ h_loc_13531 ≤ T ∧ h_loc_19627 ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ * h_loc_13531 + T⁻¹ ≤ admissible_parameter_pair / ϖ + 2 ∧
      (10 * r)⁻¹ * h_loc_19627 + T ^ 6 * Real.log S ≤
        (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (finset_spec + 1) ^ 2) + T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ∧
      (10 * r)⁻¹ * (C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤ 1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ))) ∧
    ((10 * r)⁻¹ * (C₀ * (ν + option_elim_comp_1 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (finset_spec + 1) ∧
      M * L ≤ T ^ (1 / 1000 : ℝ) ∧ (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 ∧
      (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T) := by
  obtain ⟨K, h_loc_6184⟩ : ∃ K : ℕ, K = ⌈1000 * C₀⌉₊ + 1 := ⟨_, rfl⟩
  rw [← h_loc_6184] at theta_pow_le_scale_1 h_loc_2794 hΛ ⊢
  intro S σ valuation_filtration_piece DualDerivationBasis integral_weight_condition is_compatible_embedding option_elim_comp_1 ν ϖ h_loc_13531 h_loc_19627
  have hSd : S = (h * T) ^ 3 := rfl
  have h_loc_6959 : σ = Real.sqrt (M * L) + 1 := rfl
  have h_loc_14241 : valuation_filtration_piece = (r + 1) ^ 2 * (R + T⁻¹) := rfl
  have h_loc_3052 : DualDerivationBasis = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S := rfl
  have h_loc_9872 : integral_weight_condition = valuation_filtration_piece + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2 := rfl
  have h_loc_9556 : is_compatible_embedding = DualDerivationBasis + (r + 2) * T ^ 6 * Real.log S := rfl
  have h_loc_225 : option_elim_comp_1 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := rfl
  have h_mem_1821 : ν = Real.sqrt (r ^ 3) * finset_spec := rfl
  have h_loc_18920 : ϖ = 2 / 5 * h := rfl
  have h_loc_1244 : h_loc_13531 = 3 * (admissible_parameter_pair / ϖ) + C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ) := rfl
  have h_loc_9261 : h_loc_19627 = 10 * is_compatible_embedding + C₀ * (ϖ * (ν + option_elim_comp_1 + 1) ^ 2 + admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ +
      T ^ 6 * Real.log S) := rfl
  clear_value S σ valuation_filtration_piece DualDerivationBasis integral_weight_condition is_compatible_embedding option_elim_comp_1 ν ϖ h_loc_13531 h_loc_19627
  obtain ⟨Q, u, X, Y, hA, h_le_2668, h_le_7049, h_le_2897, h_le_3594, h_le_3459, congruence_polynomial_substitution, h_le_6812, h_le_3319, h_le_7066, h_le_5707, h_le_4578, h_loc_6621, h_le_6993,
      h_loc_8380, h_le_1142, h_le_6034, h_le_5998, h_le_2387, h_le_3390, h_le_3659, h_le_8501, h_le_5213, h_le_5741, h_loc_18834, h_loc_4149, h_le_8425, polynomial_condition_6, hW,
      h_ne_zero_699, h_loc_12745⟩ :=
    AdjointInvariantProjector.configuration_map_normalization C₀ T h Θ Λ r M L R admissible_parameter_pair o S σ ϖ K D ch finset_spec valuation_filtration_piece DualDerivationBasis integral_weight_condition is_compatible_embedding option_elim_comp_1 ν h_loc_6184 hC₀ hT hΘ theta_pow_le_scale_1 h_loc_2794 hΛ h_loc_16353 hr hrM h_loc_20499 coefficient_norm_4 h_lt_858 h_le_5079 h_loc_10765 hR h_le_1058 hSd h_loc_6959 h_loc_18920 hD0 hD1 h_ne_zero_1265 h_arg_2926 h_le_1001 h_loc_5653 h_loc_14326 h_loc_14241 h_loc_3052
      h_loc_9872 h_loc_9556 h_loc_225 h_mem_1821
  unfold PointedSubmoduleFlow.logarithmic_scale_conditions at hA
  obtain ⟨h_loc_7783, hud, h_mem_1673, h_le_8416, hK, h_le_5806, adj_101, pol_110, hr0, analytic_geometry, h_le_1350, h_le_5342, h_ne_zero_368, h_loc_3705, h_le_6611, hQp,
      h_mem_608, hQs, h_le_2982, h_le_4801, log_height_linear_family, h_le_3732, exc_101, mem_base_of_mem_dvr_localizations, h_ne_zero_1094, h_le_5519, h_le_3822, h_loc_19816, h_loc_4779, hlo_148, h_loc_13274,
      hu0, h_loc_16678, hu1, h_loc_1774, h_lt_697, h_ne_zero_489, h_le_8820, htu, polynomial_bound_of_arithmetic_point, h_loc_10575, h_loc_6133, h_le_6777, h_loc_7722, h_loc_4601, h_mem_1551,
      h_le_6483, h_le_736, h_le_3894, h_le_3636, hs0, det_eq_weight_two_minor, hs1, h_loc_25162, hσ1, h_loc_22762, h_loc_23734, homogeneous_pred, h_le_1332, h_le_5848, h_le_6593,
      h_le_8384, rea_104, h_le_4321, h_le_4278, h_le_4910, matrix_submodule_condition_23, h_le_5854, h_loc_16196, h_le_797, h_le_3074, h_le_1387, h_le_8160, h_le_4319, h_le_3326,
      h_le_1627, h_lt_1339, h_le_6473, h_le_4031, hlo_128, h_le_4741, h_le_1922, h_loc_14173, matrix_submodule_eq, h_le_798, h_mem_1528, h_le_7495, h_le_8285, h_le_5879,
      h_le_6454, hS, contains_special_linear_2, hTS, h_le_2992, h_le_889, h_le_2915⟩ := hA
  have h_loc_22390 : 0 < (10 * r)⁻¹ := inv_pos.2 (by linarith)
  have h_loc_11298 : (10 * r)⁻¹ * r = 1 / 10 := by rw [mul_inv, inv_mul_cancel_right₀ hr0.ne']; norm_num
  have h_le_5710 : (10 * r)⁻¹ ≤ 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_left hr h_loc_22390.le]
  have h_le_940 : h_loc_13531 ≤ T := by
    rw [h_loc_1244]
    have a1 : C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ) ≤ Q * 3 := mul_le_mul h_le_5854 (by linarith) (by linarith) h_ne_zero_368.le
    have a2 : 6 * Q ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_368.le
    have a3 := hQp 2 (by norm_num)
    linarith
  have h_le_1438 : h_loc_19627 ≤ S / 10 ^ 9 := by
    rw [h_loc_9261]
    have a1 : 10 * is_compatible_embedding ≤ C₀ * (10 * is_compatible_embedding) := le_mul_of_one_le_left (by linarith) hC₀
    linarith
  have h_le_5946 : C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ) ≤ 1 := by
    have a1 : option_elim_comp_1 + T⁻¹ + 1 / ϖ ≤ 7 * Q ^ 2 * u⁻¹ := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) h_loc_3705) h_lt_697.le
      linarith
    have a2 : C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ) ≤ Q * (7 * Q ^ 2 * u⁻¹) :=
      mul_le_mul h_le_5854 a1 (by linarith) h_ne_zero_368.le
    have a3 : 7 * Q ^ 3 * u⁻¹ ≤ Q ^ 4 * u⁻¹ :=
      mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) h_lt_697.le
    have le_one_sub_inv_mul := h_loc_6133 4 (by norm_num)
    linarith
  have h_le_3371 : (10 * r)⁻¹ * h_loc_13531 + T⁻¹ ≤ admissible_parameter_pair / ϖ + 2 := by
    rw [h_loc_1244]
    have a1 : (10 * r)⁻¹ * (3 * (admissible_parameter_pair / ϖ)) ≤ 1 * (admissible_parameter_pair / ϖ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) h_le_1387
    have a2 : (10 * r)⁻¹ * (C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ)) ≤ (10 * r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left h_le_5946 h_loc_22390.le
    linarith
  have h_le_6008 : (10 * r)⁻¹ * h_loc_19627 + T ^ 6 * Real.log S ≤
      (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (finset_spec + 1) ^ 2) + T ^ (10000 * K) := by
    have shifted_commutator_sandwich_eq_zero : (ν + option_elim_comp_1 + 1) ^ 2 ≤ 1000 * r ^ 3 * (finset_spec + 1) ^ 2 := by
      have a1 : ν + option_elim_comp_1 + 1 ≤ 2 * (r * Real.sqrt r) * (finset_spec + 1) := by
        rw [h_mem_1821, hlo_128]
        linarith [mul_le_mul_of_nonneg_right h_le_4741 (by linarith : (0 : ℝ) ≤ finset_spec + 1)]
      have a2 : (ν + option_elim_comp_1 + 1) ^ 2 ≤ (2 * (r * Real.sqrt r) * (finset_spec + 1)) ^ 2 :=
        pow_le_pow_left₀ h_le_8425 a1 2
      have a3 : (2 * (r * Real.sqrt r) * (finset_spec + 1)) ^ 2 = 4 * r ^ 3 * (finset_spec + 1) ^ 2 := by
        rw [show (2 * (r * Real.sqrt r) * (finset_spec + 1)) ^ 2 = 4 * (r * Real.sqrt r) ^ 2 * (finset_spec + 1) ^ 2 by ring,
          h_loc_14173]
      have le_one_sub_inv_mul : 0 ≤ r ^ 3 * (finset_spec + 1) ^ 2 := mul_nonneg (pow_pos hr0 3).le (sq_nonneg _)
      linarith
    have k1' : C₀ * (ϖ * (ν + option_elim_comp_1 + 1) ^ 2) ≤ 1000 * C₀ * ϖ * r ^ 3 * (finset_spec + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (mul_nonneg analytic_geometry h_ne_zero_1094.le)
      linarith
    obtain ⟨V, h_mem_425⟩ : ∃ V : ℝ, V = 10 * (((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S)) +
        C₀ * (admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S) := ⟨_, rfl⟩
    have mul_106 : 0 ≤ V := by
      rw [h_mem_425]
      have := mul_nonneg (add_nonneg (sq_nonneg (r + 1)) (by linarith : (0 : ℝ) ≤ r + 2)) h_le_3459
      have := mul_nonneg analytic_geometry (add_nonneg h_le_1627 h_le_3459)
      linarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : V + T ^ 6 * Real.log S ≤ T ^ (10000 * K) := by
      rw [h_mem_425]
      have evr_100 : T ^ 6 * Real.log S ≤ 3 * Q * T ^ 6 := by
        linarith [mul_le_mul_of_nonneg_left h_le_736 matrix_submodule_eq.le]
      have exi_122 : (r + 1) ^ 2 + (r + 2) ≤ 2 * Q ^ 2 := by
        linarith [le_self_pow₀ h_loc_3705 (by norm_num : 2 ≠ 0)]
      have blm_100 : ((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S) ≤ (2 * Q ^ 2) * (3 * Q * T ^ 6) :=
        mul_le_mul exi_122 evr_100 h_le_3459 (by positivity)
      have par_102 : C₀ * (admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ + T ^ 6 * Real.log S) ≤
          Q * (3 * Q ^ 2 + 3 * Q * T ^ 6) :=
        mul_le_mul h_le_5854 (by linarith) (add_nonneg h_le_1627 h_le_3459) h_ne_zero_368.le
      have auxiliary_height_bound : Q ^ 3 ≤ Q ^ 3 * T ^ 6 := le_mul_of_one_le_right (pow_pos h_ne_zero_368 3).le h_le_798
      have polynomial_matrix_data_1 : Q * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_loc_3705 (by norm_num)) matrix_submodule_eq.le
      have ideal_polynomial_data : Q ^ 2 * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (h_mem_608 2 3 (by norm_num)) matrix_submodule_eq.le
      have hlo_149 : 70 * Q ^ 3 * T ^ 6 ≤ Q ^ 4 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQs 3 70 (by norm_num)) matrix_submodule_eq.le
      have assemble_block_matrix : Q ^ 4 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right (hQp 4 (by norm_num)) matrix_submodule_eq.le
      have residue_bound : 0 ≤ Q ^ 3 * T ^ 6 := (mul_pos (pow_pos h_ne_zero_368 3) matrix_submodule_eq).le
      have h_loc_24637 : T * T ^ 6 ≤ T ^ (10000 * K) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ pol_110 (by omega)
      linarith
    have split : h_loc_19627 = 10 * (ch * D) + V + C₀ * (ϖ * (ν + option_elim_comp_1 + 1) ^ 2) := by
      rw [h_loc_9261, h_loc_9556, h_loc_3052, h_mem_425]; ring
    rw [split]
    have m1 := mul_le_mul_of_nonneg_left k1' h_loc_22390.le
    have dot_product_singleton_words : (10 * r)⁻¹ * V ≤ V := mul_le_of_le_one_left mul_106 (by linarith)
    linarith
  have h_le_1888 : (10 * r)⁻¹ * (C₀ * (option_elim_comp_1 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤
      1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
    rw [h_loc_10575, h_loc_225]
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have h_loc_7483 : (10 * r)⁻¹ * r ^ 2 = r / 10 := by rw [sq, ← mul_assoc, h_loc_11298]; ring
    have c1 : (10 * r)⁻¹ * (r + 1) ^ 2 ≤ 1000 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left p1 h_loc_22390.le
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg analytic_geometry h_le_1001)
    obtain ⟨G, h_loc_19712⟩ : ∃ G : ℝ, G = (r + 1) ^ 2 * T⁻¹ + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ :=
      ⟨_, rfl⟩
    have h_le_7072 : 0 ≤ G := by
      rw [h_loc_19712]
      have := mul_nonneg (sq_nonneg (r + 1)) exc_101.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r + r + 3) exc_101.le
      linarith
    have curve_point_vanishing_of_fiber_hypotheses : C₀ * G ≤ Q * (2 * Q ^ 2 * T⁻¹) := by
      refine mul_le_mul h_le_5854 ?_ h_le_7072 h_ne_zero_368.le
      rw [h_loc_19712]
      have d1 := mul_le_mul_of_nonneg_right h_le_2897 exc_101.le
      have d2 := mul_le_mul_of_nonneg_right (by linarith : 2 * r + r + 3 ≤ 3 * Q) exc_101.le
      have d3 : 3 * Q + 2 ≤ Q ^ 2 := by
        rw [sq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ Q) h_ne_zero_368.le]
      have analytic_complexity_bound := mul_le_mul_of_nonneg_right d3 exc_101.le
      linarith
    have integer_ring_criterion_of_saturation : (10 * r)⁻¹ * (C₀ * G) ≤ C₀ * G :=
      mul_le_of_le_one_left (mul_nonneg analytic_geometry h_le_7072) (by linarith)
    have curve_point_bound_of_auxiliary_bounds : (2 * Q ^ 3 + 1) * T⁻¹ ≤ u * T⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ exc_101.le
      have e1 : 3 * Q ^ 3 ≤ Q ^ 4 := hQs 3 3 (by norm_num)
      have e2 : Q ^ 4 ≤ Q ^ 1000 := h_mem_608 4 1000 (by norm_num)
      have spe_100 : 1 ≤ Q ^ 3 := one_le_pow₀ h_loc_3705
      linarith
    have split : C₀ * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ) =
        C₀ * (r + 1) ^ 2 * o + C₀ * G := by
      rw [h_loc_19712]; ring
    rw [split]
    linarith
  have h_le_7146 : (10 * r)⁻¹ * (C₀ * (ν + option_elim_comp_1 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (finset_spec + 1) := by
    have h_ne_zero_222 : (10 * r)⁻¹ * ν = Real.sqrt r * finset_spec / 10 := by
      rw [h_mem_1821, hlo_128]
      calc (10 * r)⁻¹ * (r * Real.sqrt r * finset_spec) = ((10 * r)⁻¹ * r) * Real.sqrt r * finset_spec := by ring
        _ = Real.sqrt r * finset_spec / 10 := by rw [h_loc_11298]; ring
    have a1 : (10 * r)⁻¹ * (option_elim_comp_1 + 1) ≤ (10 * r)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) h_loc_22390.le
    have a2 : 0 ≤ Real.sqrt r * finset_spec := mul_nonneg h_lt_1339 h_loc_5653
    have a3 : (10 * r)⁻¹ * (ν + option_elim_comp_1 + 1) ≤ 1000 * Real.sqrt r * (finset_spec + 1) := by linarith
    have := mul_le_mul_of_nonneg_left a3 analytic_geometry
    linarith
  have h_le_1375 : M * L ≤ T ^ (1 / 1000 : ℝ) := by
    have hw0 : 0 < T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos adj_101 _
    have hw : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    have h_mem_1677 : Q ^ 10 ≤ T ^ (1 / 1000 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hw0.le ?_
      rw [hw, ← pow_mul]; exact hQp _ (by norm_num)
    have := le_self_pow₀ h_loc_3705 (by norm_num : 10 ≠ 0)
    linarith
  have h_le_6168 : (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 := by linarith
  have h_le_1578 : (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T := by
    have a1 : 1000 * C₀ / T = 1000 * C₀ * T⁻¹ := div_eq_mul_inv _ _
    have a2 : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
    have a3 : (10 * r)⁻¹ * (1 / ϖ) ≤ 1 / 10 * T⁻¹ := mul_le_mul h_le_5710 hlo_148 h_loc_4779.le (by norm_num)
    have le_one_sub_inv_mul : T⁻¹ ≤ C₀ * T⁻¹ := le_mul_of_one_le_left exc_101.le hC₀
    rw [a1, a2]
    linarith
  refine ⟨⟨log_height_linear_family, by linarith, h_le_889, hTS, h_le_2992, (one_div T).le, mem_base_of_mem_dvr_localizations, h_le_2915⟩, ⟨congruence_polynomial_substitution, h_le_6812⟩,
    ⟨by linarith, hσ1, h_loc_23734, by rw [h_loc_6959]; linarith [det_eq_weight_two_minor, hs0], h_le_6993.trans (hQp 4 (by norm_num)), h_le_6034⟩,
    ⟨h_loc_19816, h_loc_6621, h_le_5998, h_loc_8380, h_le_3659, h_le_8501, h_loc_12745⟩, ⟨by linarith, h_le_940, h_le_1438⟩, ⟨h_le_3371, h_le_6008, h_le_1888⟩,
    ⟨h_le_7146, h_le_1375, h_le_6168, h_le_1578⟩⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogExpBounds_1
