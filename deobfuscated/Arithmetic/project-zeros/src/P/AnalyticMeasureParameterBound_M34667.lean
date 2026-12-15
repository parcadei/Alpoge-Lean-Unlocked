module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import P.LeOfSqLeOfOneLe_M68328

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.GaloisAction.ExponentialBounds_1

theorem analytic_measure_parameter_bound {β fin_100 AnalyticActionHypotheses T measure_parameter η t Int_100 h_arg_10600 lo hi k Or ny h_loc_20774 h_loc_4098 ε mem_of_compatible_ring_lift : ℝ}
    (hβ : 0 < β) (h_measurable_7 : β ≤ fin_100) (h_le_452 : 1 ≤ AnalyticActionHypotheses) (hT : 100 ≤ T) (hθ₀ : 0 ≤ measure_parameter) (hX : measure_parameter + T⁻¹ < 1)
    (hlt_103 : 0 < η) (hη : η ≤ 1 / 50) (h_mem_30 : η⁻¹ ≤ AnalyticActionHypotheses)
    (exc_101 : 0 ≤ t) (ht : t ≤ β * AnalyticActionHypotheses) (h_le_6880 : 0 ≤ Int_100) (hPb : Int_100 ≤ AnalyticActionHypotheses ^ 3) (h_loc_7424 : 0 ≤ h_arg_10600) (h_loc_11322 : h_arg_10600 ≤ AnalyticActionHypotheses ^ 3)
    (hle_130 : 0 ≤ lo) (hlo : h_arg_10600 * lo ≤ β * AnalyticActionHypotheses) (hlt_200 : 0 ≤ hi) (hhi : hi ≤ β * AnalyticActionHypotheses) (hk : 0 ≤ k)
    (hOr : Or = k * fin_100 * (hi * measure_parameter + β * T ^ 2 * T ^ (-8 : ℤ)))
    (h_loc_2109 : 0 ≤ ny) (hny : ny ^ 2 ≤ AnalyticActionHypotheses) (h_le_5248 : 0 ≤ h_loc_20774) (h_loc_12245 : h_loc_20774 ^ 2 ≤ AnalyticActionHypotheses) (h_arg_11221 : 0 ≤ h_loc_4098) (h_lt_868 : h_loc_4098 ≤ 2 * AnalyticActionHypotheses)
    (hε : ε = (1 - Real.exp (-η)) * β)
    (h_ne_zero_940 : mem_of_compatible_ring_lift = h_arg_10600 * (lo * measure_parameter + 20 * β * T ^ (-20 : ℤ) + Or / (k * fin_100)) + β * (ny + 1) * T ^ (-8 : ℤ) +
      β * Or / (k * fin_100 ^ 2)) :
    t * measure_parameter + Int_100 * (20 * β * T ^ (-20 : ℤ)) + 4 * T ^ (-9 : ℤ) * (t * h_loc_20774 + ε * ny) +
        h_loc_4098 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) +
          2 * ε * (mem_of_compatible_ring_lift + t * h_loc_20774 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / fin_100))) ≤
      ε * (100 * AnalyticActionHypotheses ^ 6 * (measure_parameter + T⁻¹) ^ ((1 : ℝ) / 8)) := by
  have adj_101 : 0 < T := by linarith
  have hz : ∀ n : ℕ, T ^ (-(n : ℤ)) = T⁻¹ ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have differential_control_of_integrality : T ^ (-8 : ℤ) = T⁻¹ ^ 8 := hz 8
  have field_condition_of_matrix_valuation : T ^ (-9 : ℤ) = T⁻¹ ^ 9 := hz 9
  have frame_endpoint_sub_ne_zero : T ^ (-20 : ℤ) = T⁻¹ ^ 20 := hz 20
  have eval_zero_combination_eq_sq : β * T ^ 2 * T ^ (-8 : ℤ) = β * T⁻¹ ^ 6 := by
    rw [differential_control_of_integrality]
    have hTs : T * T⁻¹ = 1 := mul_inv_cancel₀ adj_101.ne'
    calc β * T ^ 2 * T⁻¹ ^ 8 = β * (T * T⁻¹) ^ 2 * T⁻¹ ^ 6 := by ring
      _ = β * T⁻¹ ^ 6 := by rw [hTs]; ring
  rw [eval_zero_combination_eq_sq] at hOr
  rw [differential_control_of_integrality, frame_endpoint_sub_ne_zero] at h_ne_zero_940
  rw [differential_control_of_integrality, field_condition_of_matrix_valuation, frame_endpoint_sub_ne_zero]
  have hs0 : 0 < T⁻¹ := inv_pos.mpr adj_101
  generalize T⁻¹ = s at hs0 hX hOr h_ne_zero_940 ⊢
  have hu0 : 0 < measure_parameter + s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set w := (measure_parameter + s) ^ ((1 : ℝ) / 8) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one hu0.le hX (by norm_num)
  have h_loc_14296 : w ^ 8 = measure_parameter + s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have exists_norm_reduction : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1.le (by norm_num)
  have h_ne_zero_401 : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  have huw : measure_parameter + s ≤ w ^ 4 := by
    rw [← h_loc_14296]; exact pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  obtain ⟨hc0, h_lt_1297⟩ := one_sub_exp_neg_bounds hlt_103 hη h_mem_30
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h_le_7267 : β ≤ 2 * AnalyticActionHypotheses * ε := by
    rw [hε]; linarith [mul_le_mul_of_nonneg_right h_lt_1297 hβ.le]
  have h_le_982 : ny ≤ AnalyticActionHypotheses := le_of_sq_le_of_one_le h_loc_2109 h_le_452 hny
  have h_loc_8552 : h_loc_20774 ≤ AnalyticActionHypotheses := le_of_sq_le_of_one_le h_le_5248 h_le_452 h_loc_12245
  have h_loc_20584 : hi * measure_parameter + β * s ^ 6 ≤ β * AnalyticActionHypotheses * (measure_parameter + s) := by
    have h1 : hi * measure_parameter ≤ β * AnalyticActionHypotheses * measure_parameter := mul_le_mul_of_nonneg_right hhi hθ₀
    have h2 : β * s ^ 6 ≤ β * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0.le hs1 (by norm_num)) hβ.le
    have h3 : β * s ≤ β * s * AnalyticActionHypotheses := le_mul_of_one_le_right (by positivity) h_le_452
    linarith
  obtain ⟨h_arg_626, h_loc_9927, -, h_le_2499, h_arg_14008, h_arg_2685⟩ :=
    analytic_action_product_estimate hβ h_measurable_7 h_le_452 hk hu0 h_loc_14296 (by positivity) h_loc_20584 hOr
  subst h_ne_zero_940
  exact measure_parameter_perturbation_bound hβ h_le_452 hs0 hθ₀ hX hw0.le huw h_ne_zero_401 exists_norm_reduction hε0 h_le_7267 exc_101 ht hPb h_loc_11322 hlo h_loc_2109 h_le_982
    h_le_5248 h_loc_8552 h_lt_868 h_arg_626 h_loc_9927 h_le_2499 h_arg_14008 h_arg_2685

end ExtendedRiemannHypothesis_1.GaloisAction.ExponentialBounds_1
