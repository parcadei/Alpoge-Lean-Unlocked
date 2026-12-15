module
public import P.BoxPlaceTest_M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem logarithmic_cutoff_error_bound {P M PrimeToLevelData T h : ℝ} (blo_104 : 2 ≤ PrimeToLevelData) (hT : 100 ≤ T) (hP0 : 0 ≤ P) (h_loc_14038 : P ≤ M)
    (hh : h ≤ P * ((1 / PrimeToLevelData) * Real.log (1 / (1 / PrimeToLevelData)) + 2 * (1 / PrimeToLevelData) +
      ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹))) :
    2 * √h ≤ √M * (4 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + 4 / T) := by
  have h_loc_16021 : 0 < PrimeToLevelData := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_8402 : Real.log 2 ≤ Real.log PrimeToLevelData := Real.log_le_log (by norm_num) blo_104
  have exc_100 := Real.log_two_gt_d9
  have hx0 : 0 ≤ 10 * Real.log PrimeToLevelData / PrimeToLevelData := div_nonneg (by linarith) h_loc_16021.le
  have ha : (1 / PrimeToLevelData) * Real.log (1 / (1 / PrimeToLevelData)) + 2 * (1 / PrimeToLevelData) ≤ 10 * Real.log PrimeToLevelData / PrimeToLevelData := by
    rw [one_div_one_div]
    have e : (1 / PrimeToLevelData) * Real.log PrimeToLevelData + 2 * (1 / PrimeToLevelData) = (Real.log PrimeToLevelData + 2) / PrimeToLevelData := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) h_loc_16021.le
  have hb : (T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹ ≤ (1 / T) ^ 2 := by
    have h_loc_19093 : Real.log (1 / (T ^ 8)⁻¹) = 8 * Real.log T := by
      rw [one_div, inv_inv, Real.log_pow]; norm_num
    have h_loc_4601 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos adj_101).trans (by linarith)
    have h5 : (100 : ℝ) ≤ T ^ 5 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    have abv_100 : 100 * T ≤ T ^ 6 := by
      have eval_zero_combination_eq_sq : T ^ 6 = T * T ^ 5 := by ring
      rw [eval_zero_combination_eq_sq]; nlinarith
    have hs0 : 0 ≤ (T ^ 8)⁻¹ := by positivity
    have hy : (1 / T) ^ 2 = (T ^ 8)⁻¹ * T ^ 6 := by
      have hT' : T ≠ 0 := adj_101.ne'
      field_simp
    rw [h_loc_19093, hy]
    have hk : 8 * Real.log T + 2 ≤ T ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hs0]
  set x := √(10 * Real.log PrimeToLevelData / PrimeToLevelData) with h_arg_1444
  have hxx : x ^ 2 = 10 * Real.log PrimeToLevelData / PrimeToLevelData := Real.sq_sqrt hx0
  have h_loc_24277 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ 1 / T := by positivity
  have h_loc_2765 : 0 ≤ x ^ 2 + (1 / T) ^ 2 := by positivity
  have first_period_eq : 0 ≤ M := hP0.trans h_loc_14038
  have hab : h ≤ M * (x ^ 2 + (1 / T) ^ 2) := by
    have hsum : (1 / PrimeToLevelData) * Real.log (1 / (1 / PrimeToLevelData)) + 2 * (1 / PrimeToLevelData) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) ≤ x ^ 2 + (1 / T) ^ 2 := by
      rw [hxx]; linarith
    calc h ≤ _ := hh
      _ ≤ P * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_left hsum hP0
      _ ≤ M * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_right h_loc_14038 h_loc_2765
  have hsq : √h ≤ √M * (x + 1 / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ x + 1 / T), ← Real.sqrt_mul first_period_eq]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg first_period_eq (mul_nonneg h_loc_24277 hy0)]
  have h_mem_1607 : 0 ≤ √M := Real.sqrt_nonneg _
  have finite_prime_condition_of_max_valuation_diff : 4 / T = 4 * (1 / T) := by ring
  rw [finite_prime_condition_of_max_valuation_diff]
  nlinarith [mul_nonneg h_mem_1607 h_loc_24277, mul_nonneg h_mem_1607 hy0]

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1
