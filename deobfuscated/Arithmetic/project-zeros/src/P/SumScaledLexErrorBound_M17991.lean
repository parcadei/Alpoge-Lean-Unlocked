module

public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.LogarithmicSetBounds

open com_125 Ari_102

theorem sum_scaled_lex_error_bound {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {κ m : ℕ} {B N : ℝ} (hN : 0 < N) (hB₀ : 0 ≤ B)
    (hBN : B * sc.T ^ 4 ≤ N) (hκ : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∑ _i ∈ Finset.range m, 2 * int_to_lex_product (κ * (m + 1) * B / N) (κ * (m + 1) * Real.log 3) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_21707 : (36 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (36 : ℝ) ≤ 10 ^ 2)
      (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 5000)) hT.1)
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hlo_101]
  rcases Nat.eq_zero_or_pos κ with h_loc_8506 | h_loc_8506
  · subst h_loc_8506
    have matrix_comparison_of_local_data : int_to_lex_product 0 0 = 0 := by
      unfold int_to_lex_product
      rw [Real.zero_rpow (by norm_num)]
      simp
    simp only [Nat.cast_zero, zero_mul, zero_div, matrix_comparison_of_local_data, mul_zero]
    exact (Real.rpow_pos_of_pos adj_101 _).le
  have hu1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast h_loc_8506
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr h_le_1469) (by linarith : (0 : ℝ) ≤ m + 1)]
  have hS : (κ : ℝ) * (m + 1) ≤ sc.T := hκ.trans hu1
  have hS0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
  have h_loc_9091 : B / N ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hN]
    have integral_base_eq : 0 < sc.T ^ 4 := by positivity
    calc B = B * sc.T ^ 4 * (sc.T ^ 4)⁻¹ := by field_simp
      _ ≤ N * (sc.T ^ 4)⁻¹ := by gcongr
      _ = (sc.T ^ 4)⁻¹ * N := mul_comm _ _
  have h_le_4907 : 0 ≤ (κ : ℝ) * (m + 1) * B / N := by positivity
  have hτ : (κ : ℝ) * (m + 1) * B / N ≤ sc.T ^ (-3 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N = ((κ : ℝ) * (m + 1)) * (B / N) := by ring
      _ ≤ sc.T * (sc.T ^ 4)⁻¹ := mul_le_mul hS h_loc_9091 (div_nonneg hB₀ hN.le) adj_101.le
      _ = sc.T ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
        field_simp
  have h_loc_20735 : ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-2 : ℝ) := by
    calc ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = sc.T ^ ((-3 : ℝ) * (3 / 4)) := (Real.rpow_mul adj_101.le _ _).symm
      _ ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_12444 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h_le_7452 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hh : (κ : ℝ) * (m + 1) * Real.log 3 ≤ 2 * sc.T := by
    calc (κ : ℝ) * (m + 1) * Real.log 3 ≤ sc.T * 2 := mul_le_mul hS h_loc_12444 h_le_7452 adj_101.le
      _ = 2 * sc.T := mul_comm _ _
  have log_height_linear_family : 0 ≤ (κ : ℝ) * (m + 1) * Real.log 3 := mul_nonneg hS0 h_le_7452
  have h_cont_91 : (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 2 * sc.T ^ (-2 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ sc.T ^ (-3 : ℝ) * (2 * sc.T) :=
          mul_le_mul hτ hh log_height_linear_family (Real.rpow_nonneg adj_101.le _)
      _ = 2 * (sc.T ^ (-3 : ℝ) * sc.T) := by ring
      _ = 2 * sc.T ^ (-2 : ℝ) := by
        rw [← Real.rpow_add_one adj_101.ne']
        norm_num
  have hk : int_to_lex_product ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 3 * sc.T ^ (-1 : ℝ) := by
    unfold int_to_lex_product
    have hsq : (3 * sc.T ^ (-1 : ℝ)) ^ 2 = 9 * sc.T ^ (-2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-1 : ℝ)) 2, ← Real.rpow_mul adj_101.le]
      norm_num
    have h2 := Real.rpow_nonneg adj_101.le (-2 : ℝ)
    calc Real.sqrt (3 * ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) +
          (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3))
        ≤ Real.sqrt ((3 * sc.T ^ (-1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 3 * sc.T ^ (-1 : ℝ) := Real.sqrt_sq (by positivity)
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) := Real.sqrt_nonneg _
  have abv_100 : (6 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have eval_zero_combination_eq_sq : (6 : ℝ) = (36 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← Real.rpow_natCast (6 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [eval_zero_combination_eq_sq]
    exact Real.rpow_le_rpow (by norm_num) h_loc_21707 (by norm_num)
  calc (m : ℝ) * (2 * int_to_lex_product ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3))
      ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (3 * sc.T ^ (-1 : ℝ))) :=
        mul_le_mul hm (by linarith) (by positivity) (by positivity)
    _ = 6 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by ring
    _ ≤ sc.T ^ ((1 : ℝ) / 2) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right abv_100 (by positivity)
    _ = sc.T ^ ((1 : ℝ) / 2 + 1 / 1000 + (-1)) := by rw [Real.rpow_add adj_101, Real.rpow_add adj_101]; ring
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)

end ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.LogarithmicSetBounds

end
