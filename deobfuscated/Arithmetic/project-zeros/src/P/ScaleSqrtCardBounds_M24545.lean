module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates.RealMeasureBounds

theorem scale_sqrt_card_bounds {T Θ N o : ℝ} (hT : 100 ≤ T) (hΘ : 100 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ 10000 ≤ T) (hN1 : 1 ≤ N)
    (h_loc_17465 : N ≤ T ^ (1 / 2000 : ℝ)) (h_le_1001 : 0 ≤ o) (ho : o ≤ T ^ (-(6 / 10 : ℝ))) :
    5000 * Θ ^ 13 * Real.sqrt N ≤ T ∧ 50 * Θ ^ 4 * N ≤ T ∧
      Real.sqrt N * o + 1 / T ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 5 / T ≤ T ^ (-(9 / 10 : ℝ)) ∧
      (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 + 5 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) ∧
      (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 + 5 / T ≤ 1 / 4 ∧
      2 * N * Θ ^ 2 ≤ T ^ (1 / 1000 : ℝ) := by
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  obtain ⟨u, h_arg_6372⟩ : ∃ u : ℝ, T ^ (1 / 10000 : ℝ) = u := ⟨_, rfl⟩
  have height_linear_forms_le : ∀ k : ℕ, T ^ ((k : ℝ) / 10000) = u ^ k := fun k => by
    rw [← h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_mul adj_101]; congr 1; ring
  have h_loc_23 : u ^ 10000 = T := by rw [← height_linear_forms_le 10000]; norm_num
  have hu0 : 0 < u := by rw [← h_arg_6372]; exact Real.rpow_pos_of_pos (by linarith) _
  have h_le_5124 : Θ ≤ u := by
    have h' : Θ ^ 10000 ≤ u ^ 10000 := by rw [h_loc_23]; exact theta_pow_le_scale_1
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h'
  have h_le_7587 : 100 ≤ u := le_trans hΘ h_le_5124
  have hu1 : 1 ≤ u := by linarith
  have polynomial_valuation_data : N ≤ u ^ 5 := by rw [← height_linear_forms_le 5]; convert h_loc_17465 using 2; norm_num
  have hsN : Real.sqrt N ≤ u ^ 3 := by
    have h_le_210 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
    have hsq : Real.sqrt N ≤ Real.sqrt ((u ^ 3) ^ 2) :=
      Real.sqrt_le_sqrt (by calc N ≤ u ^ 5 := polynomial_valuation_data
        _ ≤ u ^ 6 := h_le_210
        _ = (u ^ 3) ^ 2 := by ring)
    rwa [Real.sqrt_sq (pow_nonneg hu0.le 3)] at hsq
  obtain ⟨w, h_arg_482⟩ : ∃ w : ℝ, u⁻¹ = w := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [← h_arg_482]; exact inv_pos.mpr hu0
  have huw : u * w = 1 := by rw [← h_arg_482]; exact mul_inv_cancel₀ hu0.ne'
  have h_le_4265 : w ≤ 100⁻¹ := by rw [← h_arg_482]; exact inv_anti₀ (by norm_num) h_le_7587
  have hw1 : w ≤ 1 := by linarith
  have exists_norm_reduction : w ^ 2 ≤ 1 / 10000 := by nlinarith
  have hneg : ∀ k : ℕ, T ^ (-((k : ℝ) / 10000)) = w ^ k := fun k => by
    rw [Real.rpow_neg adj_101, height_linear_forms_le k, ← h_arg_482, inv_pow]
  have h_loc_15221 : T⁻¹ = w ^ 10000 := by rw [← h_loc_23, ← h_arg_482, inv_pow]
  have h_le_5089 : Θ * w ≤ 1 := by
    calc Θ * w ≤ u * w := mul_le_mul_of_nonneg_right h_le_5124 hw0.le
      _ = 1 := huw
  have hp : (Θ * w) ^ 10 ≤ 1 := pow_le_one₀ (mul_nonneg h_le_3767 hw0.le) h_le_5089
  have hp0 : 0 ≤ (Θ * w) ^ 10 := by positivity
  have h_le_1960 : Real.sqrt N * w ^ 3 ≤ 1 := by
    calc Real.sqrt N * w ^ 3 ≤ u ^ 3 * w ^ 3 := mul_le_mul_of_nonneg_right hsN (pow_nonneg hw0.le 3)
      _ = (u * w) ^ 3 := by ring
      _ = 1 := by rw [huw, one_pow]
  have tan_101 : 0 ≤ Real.sqrt N * w ^ 3 := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hw0.le 3)
  have s2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have X : (2 * Θ) ^ 10 * w ^ 2500 * Real.sqrt 2 + 5 * w ^ 10000 ≤ w := by
    have a1 : (Θ * w) ^ 10 * w ^ 2490 * Real.sqrt 2 ≤ w ^ 2490 * 2 := by
      calc (Θ * w) ^ 10 * w ^ 2490 * Real.sqrt 2 ≤ 1 * w ^ 2490 * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hp (pow_nonneg hw0.le _)) s2 (Real.sqrt_nonneg _)
              (mul_nonneg zero_le_one (pow_nonneg hw0.le _))
        _ = w ^ 2490 * 2 := by ring
    have evr_100 : w ^ 2489 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have blm_100 : w ^ 9999 ≤ w := pow_le_of_le_one hw0.le hw1 (by norm_num)
    calc (2 * Θ) ^ 10 * w ^ 2500 * Real.sqrt 2 + 5 * w ^ 10000
          = 1024 * ((Θ * w) ^ 10 * w ^ 2490 * Real.sqrt 2) + 5 * w ^ 10000 := by ring
      _ ≤ 1024 * (w ^ 2490 * 2) + 5 * w ^ 10000 := by linarith
      _ = w * (2048 * w ^ 2489 + 5 * w ^ 9999) := by ring
      _ ≤ w * 1 := mul_le_mul_of_nonneg_left (by linarith) hw0.le
      _ = w := mul_one w
  have finite_prime_condition_of_max_valuation_diff : T ^ (-(1 / 4 : ℝ)) = w ^ 2500 := by rw [← hneg 2500]; norm_num
  have prime_bound_of_valuation_reduction : w ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have h' : T ^ (-(1 / 10000 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rwa [show (-(1 / 10000 : ℝ)) = -(((1 : ℕ) : ℝ) / 10000) by norm_num, hneg 1, pow_one] at h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 5000 * Θ ^ 13 * Real.sqrt N ≤ 5000 * u ^ 13 * u ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_le_3767 h_le_5124 13) (by norm_num)) hsN
            (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hu0.le 13))
      _ ≤ u ^ 2 * u ^ 13 * u ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hu0.le 13))
            (pow_nonneg hu0.le 3)
      _ = u ^ 18 := by ring
      _ ≤ u ^ 10000 := pow_le_pow_right₀ hu1 (by norm_num)
      _ = T := h_loc_23
  · calc 50 * Θ ^ 4 * N ≤ 50 * u ^ 4 * u ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_le_3767 h_le_5124 4) (by norm_num)) polynomial_valuation_data
            (by linarith) (by positivity)
      _ ≤ u ^ 2 * u ^ 4 * u ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
            (pow_nonneg hu0.le 5)
      _ = u ^ 11 := by ring
      _ ≤ u ^ 10000 := pow_le_pow_right₀ hu1 (by norm_num)
      _ = T := h_loc_23
  · have eval_zero_combination_eq_sq : T ^ (-(6 / 10 : ℝ)) = w ^ 6000 := by rw [← hneg 6000]; norm_num
    have ho' : o ≤ w ^ 6000 := eval_zero_combination_eq_sq ▸ ho
    have hD : 0 < (2 * Θ) ^ 10 := pow_pos (by linarith)  10
    rw [inv_eq_one_div, le_div_iff₀ hD, one_div T, h_loc_15221]
    have a1 : Real.sqrt N * w ^ 3 * (Θ * w) ^ 10 * w     ^ 5987 ≤ w ^ 5987 :=
      mul_le_of_le_one_left (pow_nonneg hw0.le _) (by    nlinarith)
    have a2 : (Θ * w) ^ 10 * w ^ 9990 ≤ w ^ 9990 :=      mul_le_of_le_one_left (pow_nonneg hw0.le _) hp
    have evr_100 : w ^ 5987 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    have blm_100 : w ^ 9990 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    calc (Real.sqrt N * o + w ^ 10000) * (2 * Θ) ^ 10
          ≤ (Real.sqrt N * w ^ 6000 + w ^ 10000) * (2    * Θ) ^ 10 := by gcongr
      _ = 1024 * (Real.sqrt N * w ^ 3 * (Θ * w) ^ 10     * w ^ 5987 + (Θ * w) ^ 10 * w ^ 9990) := by ring
      _ ≤ 1 := by linarith
  · have field_condition_of_matrix_valuation : T ^ (-(9 / 10 : ℝ)) = w ^ 9000 := by rw [← hneg 9000]; norm_num
    rw [field_condition_of_matrix_valuation, div_eq_mul_inv 5 T, h_loc_15221]
    have b : w ^ 1000 ≤ w := pow_le_of_le_one hw0.le     hw1 (by norm_num)
    calc 5 * w ^ 10000 = (5 * w ^ 1000) * w ^ 9000 :=    by ring
      _ ≤ 1 * w ^ 9000 := mul_le_mul_of_nonneg_right     (by linarith) (pow_nonneg hw0.le _)
      _ = w ^ 9000 := one_mul _
  · rw [finite_prime_condition_of_max_valuation_diff, div_eq_mul_inv 5 T, h_loc_15221]; exact X.trans prime_bound_of_valuation_reduction
  · rw [finite_prime_condition_of_max_valuation_diff, div_eq_mul_inv 5 T, h_loc_15221]; exact X.trans (by linarith)
  · have frame_sub_ne_zero : T ^ (1 / 1000 : ℝ) = u ^ 10 := by rw [← height_linear_forms_le 10]; norm_num
    rw [frame_sub_ne_zero]
    calc 2 * N * Θ ^ 2 ≤ 2 * u ^ 5 * u ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left polynomial_valuation_data (by norm_num)) (pow_le_pow_left₀ h_le_3767 h_le_5124 2)
            (by positivity) (mul_nonneg (by norm_num) (pow_nonneg hu0.le 5))
      _ ≤ u * u ^ 5 * u ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu0.le 5))
            (by positivity)
      _ = u ^ 8 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates.RealMeasureBounds
