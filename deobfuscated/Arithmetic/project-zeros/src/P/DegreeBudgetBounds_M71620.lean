module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicPrimeSums.LogMonotonicity

theorem deg_101 (c₂ : ℕ) {S z k N T β t : ℝ} (hS : 100 ≤ S) (h_loc_8439 : 0 ≤ z) (h_mem_158 : z ≤ S) (val_151 : 1 ≤ k)
    (h_mem_802 : k ≤ S) (hN : S ^ 20 ≤ N) (h_loc_17465 : N ^ 10 ≤ T) (hT : S ^ 30 ≤ T) (hβ : T ^ 30 ≤ β) (exc_101 : 0 ≤ t)
    (ht : t ≤ 2 * z * β) :
    N * (k * (β / (2 * T))) + N * ((S ^ 7)⁻¹ * (10 * t * √(k * z))) +
        (√N * (√(k * (z + 1)) + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * √(k * z)) +
        (√N * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * √(k * N * z)) ≤ k * N * β / S ^ 4 ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
          Real.log (2 * (N * (S ^ c₂ + 2)) / (N ^ 2 * S ^ 10)⁻¹) ≤
        2 * (k * N) * β * S ^ (2 * c₂ + 13) := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_loc_22759 : S ≠ 0 := hS0.ne'
  have h_loc_6700 : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
  have lie_103 : 0 < N := by linarith
  have h_loc_1298 : N ≠ 0 := lie_103.ne'
  have h_le_5448 : 100 ≤ N := by linarith
  have pol_110 : 1 ≤ T := by linarith [one_le_pow₀ (n := 30) hS1]
  have adj_101 : 0 < T := by linarith
  have h_loc_10516 : T ≤ T ^ 30 := le_self_pow₀ pol_110 (by norm_num)
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_le_5552 : N ^ 10 ≤ β := by linarith
  have h_le_1693 : 16 ≤ S ^ 10 := by linarith [le_self_pow₀ (n := 10) hS1 (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h_loc_2923 : √(k * N * z) = √N * √(k * z) := by
      rw [show k * N * z = N * (k * z) by ring, Real.sqrt_mul lie_103.le]
    rw [h_loc_2923]
    have h_le_5648 : S ^ 10 ≤ √N := by
      have h := Real.sqrt_le_sqrt (show (S ^ 10) ^ 2 ≤ N by rw [← pow_mul]; exact hN)
      rwa [Real.sqrt_sq (by positivity)] at h
    have h_loc_16729 : √N ^ 2 = N := Real.sq_sqrt lie_103.le
    have h_le_5353 : √(k * z) ≤ S := by
      have h := Real.sqrt_le_sqrt (show k * z ≤ S * S from mul_le_mul h_mem_802 h_mem_158 h_loc_8439 hS0.le)
      rwa [Real.sqrt_mul_self hS0.le] at h
    have h_le_1083 : √(k * (z + 1)) ≤ 2 * S := by
      have h := Real.sqrt_le_sqrt (show k * (z + 1) ≤ (2 * S) ^ 2 by
        have h1 := mul_le_mul h_mem_802 (show z + 1 ≤ S + 1 by linarith) (by linarith) hS0.le
        have h2 := mul_le_mul_of_nonneg_left hS1 hS0.le
        linarith)
      rwa [Real.sqrt_sq (by positivity)] at h
    set finite_sequence_average := √N with hsN
    set sk := √(k * z) with hsk
    set h_loc_22381 := √(k * (z + 1)) with h_arg_2267
    have h_le_8504 : 0 ≤ sk := Real.sqrt_nonneg _
    have h_le_4290 : 0 ≤ h_loc_22381 := Real.sqrt_nonneg _
    have h_loc_13112 : 1 ≤ finite_sequence_average := le_trans (one_le_pow₀ hS1) h_le_5648
    have htS : t ≤ 2 * S * β := by
      have := mul_le_mul_of_nonneg_right h_mem_158 h_ne_zero_1056.le
      linarith
    have h_le_81 : t * sk ≤ 2 * S ^ 2 * β := by
      have := mul_le_mul htS h_le_5353 h_le_8504 (by positivity)
      linarith
    have h_lt_505 : 0 ≤ 10 * t * sk := by positivity
    have hρ : 10 * t * sk ≤ 20 * S ^ 2 * β := by linarith
    set X := k * N * β / (5 * S ^ 4) with hX
    have h_loc_24386 : 0 ≤ X := by positivity
    have h_le_4514 : (S ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    have h_le_1517 : 0 ≤ (S ^ 7)⁻¹ := by positivity
    have hlo_102 : ∀ c : ℝ, c ≤ 20 → c * N * β / S ^ 5 ≤ X := by
      intro c hc
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have h_loc_18083 : 100 ≤ k * S := by
        have := mul_le_mul_of_nonneg_right val_151 hS0.le
        linarith
      have h_loc_5238 : 0 ≤ N * β * S ^ 4 := by positivity
      have ha := mul_le_mul_of_nonneg_left h_loc_18083 h_loc_5238
      have hb := mul_le_mul_of_nonneg_left hc h_loc_5238
      have e : N * β * S ^ 4 * (k * S) = k * N * β * S ^ 5 := by ring
      linarith
    have h1 : N * (k * (β / (2 * T))) ≤ X := by
      rw [show N * (k * (β / (2 * T))) = k * N * β / (2 * T) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h_loc_12469 : 100 ≤ S ^ 26 := by linarith [le_self_pow₀ (n := 26) hS1 (by norm_num)]
      have h_le_6153 : S ^ 30 = S ^ 4 * S ^ 26 := by ring
      have := mul_le_mul_of_nonneg_left h_loc_12469 (by positivity : (0 : ℝ) ≤ S ^ 4)
      linarith
    have h2 : N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ X := by
      calc N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ N * ((S ^ 7)⁻¹ * (20 * S ^ 2 * β)) := by gcongr
        _ = 20 * N * β / S ^ 5 := by field_simp; try ring
        _ ≤ X := hlo_102 20 (by norm_num)
    have h3 : (finite_sequence_average * (h_loc_22381 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk) ≤ X := by
      have h_lt_382 : 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ = 16 / S ^ 10 by field_simp,
          div_le_one (by positivity)]
        exact h_le_1693
      have hc : finite_sequence_average * (h_loc_22381 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 4 * S * finite_sequence_average := by
        have ha : finite_sequence_average * (h_loc_22381 + (S ^ 7)⁻¹) ≤ finite_sequence_average * (2 * S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h_le_1524 : finite_sequence_average ≤ S * finite_sequence_average := le_mul_of_one_le_left (by linarith) hS1
        linarith
      have h_loc_8826 : 400 * S ^ 7 ≤ k * finite_sequence_average := by
        have root_relations : 400 ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hS 3
          norm_num at this
          linarith
        have e : S ^ 10 = S ^ 3 * S ^ 7 := by ring
        have h1 := mul_le_mul_of_nonneg_right root_relations (by positivity : (0 : ℝ) ≤ S ^ 7)
        have h2 := mul_le_mul_of_nonneg_right val_151 (by linarith : (0 : ℝ) ≤ finite_sequence_average)
        linarith
      calc (finite_sequence_average * (h_loc_22381 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk)
          ≤ (4 * S * finite_sequence_average) * (20 * S ^ 2 * β) := mul_le_mul hc hρ h_lt_505 (by positivity)
        _ ≤ X := by
          rw [hX, le_div_iff₀ (by positivity), ← h_loc_16729]
          have hb : 0 ≤ finite_sequence_average * β := by positivity
          have := mul_le_mul_of_nonneg_right h_loc_8826 hb
          linarith
    have h4 : (finite_sequence_average * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (finite_sequence_average * sk)) ≤ X := by
      have hA : 1 ≤ finite_sequence_average * (S ^ 7)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : S ^ 7 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
        linarith
      have hB : 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 4 * N * (N ^ 2 * S ^ 10)⁻¹ = 4 / (N * S ^ 10) by field_simp; try ring,
          div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith)
          (by positivity : (0 : ℝ) ≤ S ^ 10)
        linarith
      have hc : finite_sequence_average * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 2 * (finite_sequence_average * (S ^ 7)⁻¹) := by linarith
      have hd : t * (finite_sequence_average * sk) ≤ finite_sequence_average * (2 * S ^ 2 * β) := by
        rw [show t * (finite_sequence_average * sk) = finite_sequence_average * (t * sk) by ring]
        exact mul_le_mul_of_nonneg_left h_le_81 (by linarith)
      calc (finite_sequence_average * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (finite_sequence_average * sk))
          ≤ (2 * (finite_sequence_average * (S ^ 7)⁻¹)) * (finite_sequence_average * (2 * S ^ 2 * β)) :=
            mul_le_mul hc hd (by positivity) (by positivity)
        _ = 4 * N * β / S ^ 5 := by rw [← h_loc_16729]; field_simp; try ring
        _ ≤ X := hlo_102 4 (by norm_num)
    have integral_polynomial_hypothesis_of_aux_conditions : k * N * β / S ^ 4 = 5 * X := by rw [hX]; field_simp; try ring
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    linarith
  · set y := S ^ c₂ with hy
    have hy1 : 1 ≤ y := one_le_pow₀ hS1
    have ten_101 : S ^ (2 * c₂ + 13) = y ^ 2 * S ^ 13 := by rw [hy]; ring
    have hx : 2 * (N * (y + 2)) / (N ^ 2 * S ^ 10)⁻¹ = 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      rw [div_inv_eq_mul]; ring
    rw [hx, ten_101]
    have exh_100 : Real.log (2 * N ^ 3 * (y + 2) * S ^ 10) ≤ 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * N ^ 3 * (y + 2) * S ^ 10)
      linarith
    have size_le_theta_pow : 36000 ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) h_le_5448 3
      norm_num at this
      linarith
    have polynomial_data_11 : N ^ 7 ≤ N ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_lt_1299 : 36000 * N ^ 4 ≤ β := by
      have : 36000 * N ^ 4 ≤ N ^ 3 * N ^ 4 :=
        mul_le_mul_of_nonneg_right size_le_theta_pow (by positivity)
      have e : N ^ 3 * N ^ 4 = N ^ 7 := by ring
      linarith
    have hyy' : y ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have h_loc_7969 : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have h_le_5141 : 1 ≤ S ^ 13 := one_le_pow₀ hS1
    have h_loc_5511 : y ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 ≤ y ^ 2 * S ^ 13 := le_mul_of_one_le_right (by positivity) h_le_5141
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) val_151
      linarith [hyy']
    have valuation_condition_of_analytic_hypotheses : y ^ 2 * S ^ 10 ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 * S ^ 10 ≤ y ^ 2 * S ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) (by positivity)
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) val_151
      linarith
    have h_loc_5238 : 0 ≤ N * β := by positivity
    calc N * (β * y) + N * 2000 * (N * (y + 2)) * Real.log (2 * N ^ 3 * (y + 2) * S ^ 10)
        ≤ N * (β * y) + N * 2000 * (N * (y + 2)) * (2 * N ^ 3 * (y + 2) * S ^ 10) := by
          gcongr
      _ = N * β * y + 4000 * N ^ 5 * (y + 2) ^ 2 * S ^ 10 := by ring
      _ ≤ N * β * y + 36000 * N ^ 4 * (N * y ^ 2 * S ^ 10) := by
          have := mul_le_mul_of_nonneg_left h_loc_7969 (by positivity : (0 : ℝ) ≤ 4000 * N ^ 5 * S ^ 10)
          linarith
      _ ≤ N * β * y + β * (N * y ^ 2 * S ^ 10) := by gcongr
      _ ≤ 2 * (k * N) * β * (y ^ 2 * S ^ 13) := by
          have h1 := mul_le_mul_of_nonneg_left h_loc_5511 h_loc_5238
          have h2 := mul_le_mul_of_nonneg_left valuation_condition_of_analytic_hypotheses h_loc_5238
          linarith

end ExtendedRiemannHypothesis_1.LogarithmicPrimeSums.LogMonotonicity
