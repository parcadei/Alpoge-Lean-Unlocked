import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.LogarithmicErrorTerm_M58424

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

private noncomputable def scale_sequence (i : ℕ) : ℝ := if 2 ≤ i then 1 / ((i : ℝ) * √(i : ℝ)) else 0

private lemma measure_weight_nonneg (i : ℕ) : 0 ≤ scale_sequence i := by
  unfold scale_sequence; split_ifs <;> positivity

private lemma binary_comparison_spec (N : ℕ) :
    1 / (((N + 2 : ℕ) : ℝ) * √((N + 2 : ℕ) : ℝ)) ≤ 2 / √((N : ℝ) + 1) - 2 / √((N : ℝ) + 2) := by
  have ha : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √((N : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
  have polynomial_differentiation : √((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hb2 : √((N : ℝ) + 2) ^ 2 = (N : ℝ) + 2 := Real.sq_sqrt (by positivity)
  set a := √((N : ℝ) + 1)
  set b := √((N : ℝ) + 2)
  have hcast : (((N + 2 : ℕ) : ℝ)) = b ^ 2 := by rw [hb2]; push_cast; ring
  rw [hcast, Real.sqrt_sq hb.le]
  have hab : a ≤ b := by nlinarith
  have h1 : (b - a) * (a + b) = 1 := by nlinarith
  have hapb : 0 < a + b := by linarith
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (2 * b - a * 2) * (b ^ 2 * b) * (a + b) = 2 * b ^ 3 := by
    linear_combination (2 * b ^ 3) * h1
  have h3 : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith [mul_pos ha hb]
  refine le_of_mul_le_mul_right ?_ hapb
  nlinarith

private lemma partial_sum_le_two_sub_remainder (M : ℕ) :
    ∑ i ∈ Finset.range (M + 2), scale_sequence i ≤ 2 - 2 / √((M : ℝ) + 1) := by
  induction M with
  | zero => simp [Finset.sum_range_succ, scale_sequence]
  | succ M ih =>
    rw [show M + 1 + 2 = (M + 2) + 1 by ring, Finset.sum_range_succ]
    have hs := binary_comparison_spec M
    have hc : scale_sequence (M + 2) = 1 / (((M + 2 : ℕ) : ℝ) * √((M + 2 : ℕ) : ℝ)) := by
      unfold scale_sequence; split_ifs with h
      · rfl
      · omega
    have e : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 := by push_cast; ring
    rw [e, hc]
    linarith

private lemma sum_measure_weight_le (N : ℕ) : ∑ i ∈ Finset.range N, scale_sequence i ≤ 2 := by
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N <;> simp [scale_sequence]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    have h := partial_sum_le_two_sub_remainder M
    have : 0 ≤ 2 / √((M : ℝ) + 1) := by positivity
    linarith

private lemma mangoldt_integral_le_reciprocal (n : ℕ) (hn : 2 ≤ n) (Y : ℝ) (hY : 1 ≤ Y) :
    ∫ x in (1 : ℝ)..Y, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + x) / x
      ≤ 1 / ((n : ℝ) * √(n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hs : √(n : ℝ) = Real.exp (Real.log n * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]
  have height_bound_prod : (n : ℝ) * √(n : ℝ) = Real.exp (Real.log n * (1 / 2 + 1)) := by
    rw [hs, show Real.log n * (1 / 2 + 1) = Real.log n + Real.log n * (1 / 2) by ring,
      Real.exp_add, Real.exp_log hnpos]
  have he : Real.exp (-(Real.log n * (1 / 2 + 1))) = 1 / ((n : ℝ) * √(n : ℝ)) := by
    rw [height_bound_prod, Real.exp_neg, one_div (Real.exp _)]
  set L := Real.log n with hL
  have h_loc_11313 : 0 < L := Real.log_pos hn1
  have h_le_3902 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have h_loc_8515 : ArithmeticFunction.vonMangoldt n ≤ L := ArithmeticFunction.vonMangoldt_le_log
  have h_loc_24996 : (fun x : ℝ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + x) / x)
      = fun x => ArithmeticFunction.vonMangoldt n * Real.exp (-(L * (1 / 2 + x))) / x := by
    funext x; rw [Real.rpow_def_of_pos hnpos, Real.exp_neg]; ring
  have hcont : Continuous fun x : ℝ => Real.exp (-(L * (1 / 2 + x))) := by fun_prop
  have hmono : ∫ x in (1 : ℝ)..Y, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + x) / x
      ≤ ∫ x in (1 : ℝ)..Y, ArithmeticFunction.vonMangoldt n * Real.exp (-(L * (1 / 2 + x))) := by
    rw [h_loc_24996]
    apply intervalIntegral.integral_mono_on hY
    · apply ContinuousOn.intervalIntegrable
      refine ((continuous_const.mul hcont).continuousOn).div continuousOn_id ?_
      intro x hx
      rw [Set.uIcc_of_le hY] at hx
      exact (by linarith [hx.1] : (0 : ℝ) < x).ne'
    · exact (continuous_const.mul hcont).intervalIntegrable _ _
    · intro x hx
      exact div_le_self (mul_nonneg h_le_3902 (Real.exp_pos _).le) hx.1
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) Y,
      HasDerivAt (fun x => -Real.exp (-(L * (1 / 2 + x))) / L) (Real.exp (-(L * (1 / 2 + x)))) x := by
    intro x _
    have h := ((((hasDerivAt_id' x).const_add (1 / 2)).const_mul L).neg.exp.neg.div_const L)
    have h_lt_325 : L ≠ 0 := h_loc_11313.ne'
    convert h using 1
    simp only [Pi.neg_apply]
    field_simp
  have hint : ∫ x in (1 : ℝ)..Y, Real.exp (-(L * (1 / 2 + x)))
      = -Real.exp (-(L * (1 / 2 + Y))) / L - -Real.exp (-(L * (1 / 2 + 1))) / L :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, hint] at hmono
  have h_mem_1528 : 0 ≤ Real.exp (-(L * (1 / 2 + Y))) / L := by positivity
  have exists_square_parameter_configuration : -Real.exp (-(L * (1 / 2 + Y))) / L - -Real.exp (-(L * (1 / 2 + 1))) / L
      ≤ Real.exp (-(L * (1 / 2 + 1))) / L := by
    rw [neg_div, neg_div]; linarith
  rw [← he]
  calc _ ≤ _ := hmono
    _ ≤ ArithmeticFunction.vonMangoldt n * (Real.exp (-(L * (1 / 2 + 1))) / L) :=
        mul_le_mul_of_nonneg_left exists_square_parameter_configuration h_le_3902
    _ = ArithmeticFunction.vonMangoldt n / L * Real.exp (-(L * (1 / 2 + 1))) := by ring
    _ ≤ 1 * Real.exp (-(L * (1 / 2 + 1))) :=
        mul_le_mul_of_nonneg_right ((div_le_one h_loc_11313).2 h_loc_8515) (Real.exp_pos _).le
    _ = Real.exp (-(L * (1 / 2 + 1))) := one_mul _

theorem logarithmic_integral_le_two (Y : ℝ) (hY : 1 ≤ Y) :
    ∫ α in (1 : ℝ)..Y, logarithmic_bound_1 (1 / 2 + α) / α ≤ 2 := by
  set F : ℕ → ℝ → ℝ := fun n x =>
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + x) / x with hF
  have h_loc_18716 : ∀ n : ℕ, n < 2 → F n = fun _ => 0 := by
    intro n hn
    have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
      interval_cases n
      · simp
      · exact ArithmeticFunction.vonMangoldt_apply_one
    funext x; simp [hF, h0]
  have hint : ∀ n, MeasureTheory.IntegrableOn (F n) (Set.Ioc 1 Y) := by
    intro n
    rcases lt_or_ge n 2 with hn | hn
    · rw [h_loc_18716 n hn]; exact MeasureTheory.integrableOn_zero
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hc : ContinuousOn (F n) (Set.Icc 1 Y) := by
        have h_loc_24996 : F n = fun x => ArithmeticFunction.vonMangoldt n *
            Real.exp (-(Real.log n * (1 / 2 + x))) / x := by
          funext x; simp only [hF]
          rw [Real.rpow_def_of_pos hnpos, Real.exp_neg]; ring
        rw [h_loc_24996]
        refine ((by fun_prop : Continuous fun x : ℝ => ArithmeticFunction.vonMangoldt n *
          Real.exp (-(Real.log n * (1 / 2 + x)))).continuousOn).div continuousOn_id ?_
        intro x hx
        exact (by linarith [hx.1] : (0 : ℝ) < x).ne'
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ n, ∀ x ∈ Set.Ioc (1 : ℝ) Y, 0 ≤ F n x := by
    intro n x hx
    simp only [hF]
    have : (0 : ℝ) < x := by linarith [hx.1]
    exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) this.le
  have hle : ∀ n, ∫ x in Set.Ioc 1 Y, F n x ≤ scale_sequence n := by
    intro n
    rcases lt_or_ge n 2 with hn | hn
    · rw [h_loc_18716 n hn]; simp [scale_sequence, show ¬ 2 ≤ n by omega]
    · rw [← intervalIntegral.integral_of_le hY]
      have hc : scale_sequence n = 1 / ((n : ℝ) * √(n : ℝ)) := by
        unfold scale_sequence; split_ifs with h
        · rfl
        · omega
      rw [hc]
      exact mangoldt_integral_le_reciprocal n hn Y hY
  have hcs : Summable scale_sequence := summable_of_sum_range_le measure_weight_nonneg sum_measure_weight_le
  have hnorm : ∀ n, ∫ x in Set.Ioc 1 Y, ‖F n x‖ = ∫ x in Set.Ioc 1 Y, F n x := by
    intro n
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact Real.norm_of_nonneg (hnn n x hx)
  have hI0 : ∀ n, 0 ≤ ∫ x in Set.Ioc 1 Y, F n x :=
    fun n => MeasureTheory.setIntegral_nonneg measurableSet_Ioc (hnn n)
  have hIs : Summable fun n => ∫ x in Set.Ioc 1 Y, F n x := Summable.of_nonneg_of_le hI0 hle hcs
  have hsum : Summable fun n => ∫ x in Set.Ioc 1 Y, ‖F n x‖ := by
    simp_rw [hnorm]; exact hIs
  rw [intervalIntegral.integral_of_le hY]
  calc ∫ x in Set.Ioc 1 Y, logarithmic_bound_1 (1 / 2 + x) / x = ∫ x in Set.Ioc 1 Y, ∑' n, F n x := by
        congr 1; funext x; simp only [logarithmic_bound_1, hF]; rw [tsum_div_const]
    _ = ∑' n, ∫ x in Set.Ioc 1 Y, F n x :=
        (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum).symm
    _ ≤ ∑' n, scale_sequence n := hIs.tsum_le_tsum hle hcs
    _ ≤ 2 := Real.tsum_le_of_sum_range_le measure_weight_nonneg sum_measure_weight_le

end ComplexLogIntegrals
end Deduction_1
