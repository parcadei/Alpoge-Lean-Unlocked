module
public import P.FiniteMeasureScaleBounds_M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem decay_le_twice_error {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {M t : ℝ} (hM₁ : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (ht : sc.T ≤ t) :
    2 / t + 2 * com_125.int_to_lex_product (M * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
  set T := sc.T with h_arg_14208
  have h_loc_22210 : (100 : ℝ) ≤ T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have first_period_eq : 0 ≤ M := by linarith
  have h_loc_11725 : M ≤ T ^ (1 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_le_4907 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg first_period_eq (Real.rpow_nonneg adj_101.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_loc_11725 (Real.rpow_nonneg adj_101.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
  have neg_three_quarters_lt_im : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul adj_101.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hh : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_cont_91 : M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-9 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hτ hh (Real.rpow_nonneg adj_101.le _) (Real.rpow_nonneg adj_101.le _)
      _ = T ^ (-8 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul adj_101.le]; norm_num
  have hk : com_125.int_to_lex_product (M * T ^ (-10 : ℝ)) (T ^ (1 / 2000 : ℝ)) ≤ 2 * T ^ (-3 : ℝ) := by
    unfold com_125.int_to_lex_product
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4)
          + M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ))
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have htT : 2 / t ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) adj_101 ht
  have hs : (3 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) adj_101.le]; linarith
  have hfin : 3 * T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := by
    calc 3 * T ^ (-1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg adj_101.le _)
      _ = T ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add adj_101]; norm_num
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 8 = T ^ (-((1 / 3 : ℝ) ^ 8)) := rfl
  rw [hlo_101]
  have : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  nlinarith [hk, h3, htT, hfin, this]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1
