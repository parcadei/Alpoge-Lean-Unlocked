import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.WeightedSeriesTerm_M01456
import P.ExistsUniformLatticeSumBound_M67446
import P.LogarithmicErrorTerm_M58424
import P.SummableWeightedZeroOrders_M22806
import P.IntegralMulShiftBound_M15934
import P.LogarithmicIntegralLeTwo_M01239
import P.SummableVonMangoldtDivRpow_M67717

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

private lemma log_three_lt_eleven_tenths : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp (11 / 10) ^ 10 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h3 : (3 : ℝ) ^ 10 < Real.exp (11 / 10) ^ 10 := by
    rw [h2]
    calc (3 : ℝ) ^ 10 < 2.7182818283 ^ 11 := by norm_num
      _ < Real.exp 1 ^ 11 := by gcongr
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).1 h3

private lemma nine_fifths_lt_log_two_pi : 9 / 5 < Real.log (2 * Real.pi) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h := Real.exp_one_lt_d9
  have hp := Real.pi_gt_d2
  have h2 : Real.exp (9 / 5) ^ 5 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp (9 / 5) ^ 5 < (2 * Real.pi) ^ 5 := by
    rw [h2]
    calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
      _ < (2 * 3.14) ^ 5 := by norm_num
      _ < (2 * Real.pi) ^ 5 := by gcongr
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by norm_num)).1 h3

private lemma zero_multiplicity_sum (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (x ^ 2 + (ρ : ℂ).im ^ 2))) := by
  refine (summable_weighted_zero_orders_2 F hF hG hz).of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
  · have : 0 < x ^ 2 + (ρ : ℂ).im ^ 2 := by nlinarith [sq_nonneg (ρ : ℂ).im]
    positivity
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply one_div_le_one_div_of_le (by nlinarith [sq_nonneg (ρ : ℂ).im])
    nlinarith

private lemma weighted_zero_sum_regularity (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (Y : ℝ) :
    AntitoneOn (fun α : ℝ => Core.weighted_functional F (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2))) (Set.Icc 1 Y) := by
  intro x hx y hy hxy
  simp only [Core.weighted_functional]
  refine Summable.tsum_le_tsum (fun ρ => ?_) (zero_multiplicity_sum F hF hG hz y hy.1)
    (zero_multiplicity_sum F hF hG hz x hx.1)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply one_div_le_one_div_of_le (by nlinarith [sq_nonneg (ρ : ℂ).im, hx.1])
  nlinarith [hx.1]

private lemma logarithmic_quotient_antitone_on (Y : ℝ) :
    AntitoneOn (fun α : ℝ => logarithmic_bound_1 (1 / 2 + α) / α) (Set.Icc 1 Y) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [hx.1]
  have wed_100 : logarithmic_bound_1 (1 / 2 + y) ≤ logarithmic_bound_1 (1 / 2 + x) := by
    unfold logarithmic_bound_1
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_von_mangoldt_div_rpow _ (by linarith [hy.1]))
      (summable_von_mangoldt_div_rpow _ (by linarith [hx.1]))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_pos_of_pos (by linarith) _)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc logarithmic_bound_1 (1 / 2 + y) / y ≤ logarithmic_bound_1 (1 / 2 + x) / y := by
        apply div_le_div_of_nonneg_right wed_100; linarith
    _ ≤ logarithmic_bound_1 (1 / 2 + x) / x := div_le_div_of_nonneg_left (logarithmic_bound_nonneg_1 _) hx0 hxy

private noncomputable def map_integral_apply (l A M : ℝ) (x : ℝ) : ℝ :=
  l / 2 * Real.log x + 2 * M * (Real.log (x - 1 / 2) - Real.log (x + 1 / 2)) +
    A * (Real.log x ^ 2 / 4 - 3 / 4 * x⁻¹ - Real.log (2 * Real.pi) / 2 * Real.log x)

private noncomputable def growth_majorant (l A M : ℝ) (x : ℝ) : ℝ :=
  l / 2 * (1 / x) + M * (2 / (x - 1 / 2) - 2 / (x + 1 / 2)) +
    A * (Real.log x / (2 * x) + 3 / (4 * x ^ 2) - Real.log (2 * Real.pi) / (2 * x))

private lemma has_deriv_at_logarithmic_primitive (l A M x : ℝ) (hx : 1 / 2 < x) :
    HasDerivAt (map_integral_apply l A M) (growth_majorant l A M x) x := by
  have h0 : x ≠ 0 := by intro h; linarith
  have h1 : x - 1 / 2 ≠ 0 := by intro h; linarith
  have h2 : x + 1 / 2 ≠ 0 := by intro h; linarith
  have hl := Real.hasDerivAt_log h0
  have level_ne_one := ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).log h1
  have exc_100 := ((hasDerivAt_id x).add_const (1 / 2 : ℝ)).log h2
  have hinv := hasDerivAt_inv h0
  have hA1 := ((hl.pow 2).div_const 4).sub (hinv.const_mul (3 / 4))
  have hA2 := (hA1.sub (hl.const_mul (Real.log (2 * Real.pi) / 2))).const_mul A
  have hB := (level_ne_one.sub exc_100).const_mul (2 * M)
  have := ((hl.const_mul (l / 2)).add hB).add hA2
  convert this using 1
  · funext y; simp [map_integral_apply]
  · simp only [growth_majorant, id]
    field_simp
    ring

private lemma weighted_logarithmic_pointwise_bound (f : ℝ → ℝ) (l A M Y : ℝ) (hY : 1 ≤ Y) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hf : IntervalIntegrable f MeasureTheory.volume 1 Y)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ α : ℝ, 1 ≤ α → α * f α ≤ l / 2 + M * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
      A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + logarithmic_bound_1 (1 / 2 + α))) :
    ∫ α in (1 : ℝ)..Y, f α ≤ l / 2 * Real.log Y +
      A * (Real.log Y ^ 2 / 4 - 9 / 10 * Real.log Y + 11 / 4) + 11 / 5 * M := by
  have hcont : ContinuousOn (growth_majorant l A M) (Set.uIcc 1 Y) := by
    intro x hx
    rw [Set.uIcc_of_le hY] at hx
    have hx1 := hx.1
    apply ContinuousAt.continuousWithinAt
    unfold growth_majorant
    fun_prop (disch := first | (intro h; nlinarith) | positivity)
  have h_mem_2318 : IntervalIntegrable (growth_majorant l A M) MeasureTheory.volume 1 Y :=
    hcont.intervalIntegrable
  have h_mem_1743 : IntervalIntegrable (fun α : ℝ => logarithmic_bound_1 (1 / 2 + α) / α) MeasureTheory.volume 1 Y := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hY]
    exact logarithmic_quotient_antitone_on Y
  have h_mem_879 : IntervalIntegrable (fun α : ℝ => growth_majorant l A M α + A * (logarithmic_bound_1 (1 / 2 + α) / α))
      MeasureTheory.volume 1 Y := h_mem_2318.add (h_mem_1743.const_mul A)
  have hle : ∀ α ∈ Set.Icc (1 : ℝ) Y, f α ≤ growth_majorant l A M α + A * (logarithmic_bound_1 (1 / 2 + α) / α) := by
    intro α hα
    have hα1 := hα.1
    have hα0 : 0 < α := by linarith
    have hL : Real.log ((α + 3 / 2) / (2 * Real.pi)) ≤
        Real.log α + 3 / (2 * α) - Real.log (2 * Real.pi) := by
      rw [Real.log_div (by linarith) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (show 0 < (α + 3 / 2) / α by positivity)
      rw [Real.log_div (by linarith) hα0.ne'] at h
      have e : (α + 3 / 2) / α - 1 = 3 / (2 * α) := by field_simp; ring
      linarith
    have h_loc_13903 : Real.log ((α + 3 / 2) / (2 * Real.pi)) / (2 * α) ≤
        Real.log α / (2 * α) + 3 / (4 * α ^ 2) - Real.log (2 * Real.pi) / (2 * α) := by
      have e : Real.log α / (2 * α) + 3 / (4 * α ^ 2) - Real.log (2 * Real.pi) / (2 * α) =
          (Real.log α + 3 / (2 * α) - Real.log (2 * Real.pi)) / (2 * α) := by
        field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right hL (by positivity)
    have h1 : f α ≤ (l / 2 + M * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + logarithmic_bound_1 (1 / 2 + α))) / α := by
      rw [le_div_iff₀ hα0, mul_comm]; exact exists_ad_nilpotent_eigenvector_of_row_pairings α hα1
    have h2 : (l / 2 + M * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + logarithmic_bound_1 (1 / 2 + α))) / α =
        l / 2 * (1 / α) + M * (2 / (α - 1 / 2) - 2 / (α + 1 / 2)) +
        A * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / (2 * α)) + A * (logarithmic_bound_1 (1 / 2 + α) / α) := by
      have h3 : α - 1 / 2 ≠ 0 := by intro h; linarith
      have h4 : α + 1 / 2 ≠ 0 := by intro h; linarith
      have hm : (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) / α = 2 / (α - 1 / 2) - 2 / (α + 1 / 2) := by
        rw [div_add_div _ _ h4 h3, div_sub_div _ _ h3 h4, div_div,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero h4 h3) hα0.ne') (mul_ne_zero h3 h4)]
        ring
      rw [← hm]
      ring
    rw [h2] at h1
    have h5 := mul_le_mul_of_nonneg_left h_loc_13903 hA
    simp only [growth_majorant]
    linarith
  refine (intervalIntegral.integral_mono_on hY hf h_mem_879 hle).trans ?_
  rw [intervalIntegral.integral_add h_mem_2318 (h_mem_1743.const_mul A), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => has_deriv_at_logarithmic_primitive l A M x (by
      rw [Set.uIcc_of_le hY] at hx; linarith [hx.1])) h_mem_2318]
  have wed_100 := logarithmic_integral_le_two Y hY
  have e1 : Real.log (1 - 1 / 2) - Real.log (1 + 1 / 2) = -Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
    rw [one_div, Real.log_inv]
  have e2 : Real.log (Y - 1 / 2) ≤ Real.log (Y + 1 / 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_loc_3706 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have h3 := log_three_lt_eleven_tenths
  have h_loc_10413 := nine_fifths_lt_log_two_pi
  have h_loc_18723 : 0 ≤ Y⁻¹ := by positivity
  simp only [map_integral_apply, Real.log_one]
  rw [e1]
  nlinarith [mul_nonneg hM (sub_nonneg.2 e2), mul_nonneg hM (sub_pos.2 h3).le,
    mul_nonneg hA (sub_nonneg.2 wed_100), mul_nonneg hA h_loc_18723,
    mul_nonneg hA (mul_nonneg h_loc_3706 (sub_pos.2 h_loc_10413).le)]

theorem finite_product_zero_estimate {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.dirichlet_series_bound (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.l_series_condition (fun s => ∏ j ∈ S, F j s)) (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ j ∈ S, Core.weighted_functional (F j) (fun ρ => ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + ρ.im ^ 2)) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 * Real.log Y +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) *
          (Real.log Y ^ 2 / 4 - 9 / 10 * Real.log Y + 11 / 4) +
        11 / 5 * ∑ j ∈ S, (m j : ℝ) := by
  have h_ne_zero_861 : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have first_period_eq : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hint : ∀ j ∈ S, IntervalIntegrable
      (fun α : ℝ => Core.weighted_functional (F j) (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2))) MeasureTheory.volume 1 Y := by
    intro j hj
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hY]
    exact weighted_zero_sum_regularity (F j) (hF j hj).1 (hF j hj).2.1 (hF j hj).2.2.1 Y
  rw [Finset.sum_congr rfl (fun j hj => weighted_sum_interval_integral (F j) (hF j hj).1 (hF j hj).2.1
    (hF j hj).2.2.1 Y hY), ← intervalIntegral.integral_finsetSum hint]
  have h_loc_12438 : IntervalIntegrable
      (fun α : ℝ => ∑ j ∈ S, Core.weighted_functional (F j) (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2)))
      MeasureTheory.volume 1 Y := by
    convert IntervalIntegrable.sum S hint using 1
    funext α
    simp [Finset.sum_apply]
  refine weighted_logarithmic_pointwise_bound _ _ _ _ Y hY h_ne_zero_861 first_period_eq h_loc_12438 (fun α hα => ?_)
  have hα0 : 0 < α := by linarith
  have key : ∀ j ∈ S, α * Core.weighted_functional (F j) (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2)) =
      Core.weighted_functional (F j) (fun ρ => α / (α ^ 2 + ρ.im ^ 2)) := by
    intro j _
    unfold Core.weighted_functional
    rw [← tsum_mul_left]
    congr 1
    funext ρ
    have : 0 < α ^ 2 + (ρ : ℂ).im ^ 2 := by nlinarith [sq_nonneg (ρ : ℂ).im]
    field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl key]
  exact lseries_product_estimate S F c m a b Q hF hsym α (by linarith)

end ComplexLogIntegrals
end Deduction_1
