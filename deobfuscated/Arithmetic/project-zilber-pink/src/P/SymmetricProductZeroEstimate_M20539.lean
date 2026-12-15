import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.WeightedSeriesTerm_M01456
import P.ExistsUniformLatticeSumBound_M67446
import P.LogarithmicErrorTerm_M58424
import P.SumMapProductsFactor_M89190
import P.PartialSumLeForwardDifference_M92559

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

private lemma logarithmic_bound_nonneg (l A M T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hT : 10 ≤ T) : 0 ≤ logarithmic_error_term l A M T := by
  unfold logarithmic_error_term
  have hL : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have hq : 0 ≤ Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4 := by
    nlinarith [sq_nonneg (Real.log (2 * T) - 9 / 5)]
  have hr : 0 ≤ 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) := by
    have : 0 < 2 * T - 1 / 2 := by linarith
    have : 0 < 2 * T + 1 / 2 := by linarith
    positivity
  have exists_minor_with_bounded_coordinates_1 : 0 ≤ l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M := by
    nlinarith [mul_nonneg hl hL, mul_nonneg hA hq]
  have log_product_ratio_le_matrix_bound : 0 ≤ l / 2 + 3 / 2 * M + 3 / 2 * A := by linarith
  have sum_finite_place_le_height : 0 ≤ l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by
    nlinarith [mul_nonneg hM hr, mul_nonneg hA (by linarith : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)]
  have hp := Real.pi_pos
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) exists_minor_with_bounded_coordinates_1) (mul_nonneg (by positivity) log_product_ratio_le_matrix_bound))
    (mul_nonneg (by positivity) sum_finite_place_le_height)

private lemma weighted_sum_difference_formula (map_polynomial_family_comp : ℕ → ℝ) (μ y h : ℝ) :
    ‖(∑ n ∈ Finset.Iic ⌊y + h⌋₊, ((map_polynomial_family_comp n : ℝ) : ℂ) * (((y + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, ((map_polynomial_family_comp n : ℝ) : ℂ) * ((y : ℂ) - n)) -
      (h : ℂ) * ((μ : ℝ) : ℂ) * ((y + h / 2 - 3 / 2 : ℝ) : ℂ)‖ =
    |(∑ n ∈ Finset.Iic ⌊y + h⌋₊, map_polynomial_family_comp n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, map_polynomial_family_comp n * (y - n)) -
      h * μ * (y + h / 2 - 3 / 2)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem symmetric_product_zero_estimate {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.dirichlet_series_bound (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.l_series_condition (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω)
    (hpos : ∀ n : ℕ, 0 ≤ (∑ j ∈ S, w j * c j n).re ∧ (∑ j ∈ S, w j * c j n).im = 0)
    (hM : (∑ j ∈ S, w j * (m j : ℂ)).im = 0) (x : ℝ) (hx : 16 ≤ x) :
    |∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n).re - (∑ j ∈ S, w j * (m j : ℂ)).re * x| ≤
      ω * real_scale_function (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) x := by
  rcases S.eq_empty_or_nonempty with hS | eva_108
  · subst hS
    simp [real_scale_function, logarithmic_error_term]
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := eva_108
  have hω : 0 ≤ ω := le_trans (norm_nonneg _) (hw eventually_eq_of_equal_invariants hj0)
  have hx0 : 0 ≤ x := by linarith
  have h_le_2463 : 4 ≤ √x := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hh : 0 < √x := by linarith
  have h_mem_288 : 2 ≤ x - √x := by
    nlinarith [mul_nonneg (sub_nonneg.2 h_le_2463) (by linarith : (0 : ℝ) ≤ √x + 1)]
  have hxh : √x ≤ x := by linarith
  obtain ⟨map_polynomial_family_comp, h_arg_7209⟩ : ∃ map_polynomial_family_comp : ℕ → ℝ, map_polynomial_family_comp = fun n => (∑ j ∈ S, w j * c j n).re := ⟨_, rfl⟩
  have h_ne_zero_1195 : ∀ n, 0 ≤ map_polynomial_family_comp n := fun n => by rw [h_arg_7209]; exact (hpos n).1
  have hc : ∀ n, ∑ j ∈ S, w j * c j n = ((map_polynomial_family_comp n : ℝ) : ℂ) := fun n => by
    apply Complex.ext
    · rw [Complex.ofReal_re, h_arg_7209]
    · rw [Complex.ofReal_im]; exact (hpos n).2
  obtain ⟨μ, h_arg_11858⟩ : ∃ μ : ℝ, μ = (∑ j ∈ S, w j * (m j : ℂ)).re := ⟨_, rfl⟩
  have h_loc_2581 : ∑ j ∈ S, w j * (m j : ℂ) = ((μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, h_arg_11858]
    · rw [Complex.ofReal_im]; exact hM
  have h_le_122 : |μ| ≤ ω * ∑ j ∈ S, (m j : ℝ) := by
    rw [h_arg_11858]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have : ‖((m j : ℕ) : ℂ)‖ = (m j : ℝ) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hw j hj) (Nat.cast_nonneg _)
  have hl : 0 ≤ ∑ j ∈ S, Real.log (Q j) := Finset.sum_nonneg fun j hj => by
    have := hF j hj
    unfold Core.dirichlet_series_bound at this
    exact Real.log_nonneg this.2.2.2.1
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_loc_12930 : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have pol_110 : (1 : ℝ) ≤ 2 * (√x + 1) := by linarith
  have h_loc_23 : 2 * (x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have h_iff_20 : 2 * (x - √x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have key := finite_product_valuation_estimate S F c m a b Q hF hsym w ω hw x (√x) (2 * (√x + 1))
    (by linarith) hh pol_110 h_loc_23
  simp only [hc, h_loc_2581] at key
  rw [weighted_sum_difference_formula] at key
  have grading_compatibility_of_conjugation := finite_product_valuation_estimate S F c m a b Q hF hsym w ω hw (x - √x) (√x) (2 * (√x + 1))
    h_mem_288 hh pol_110 h_iff_20
  simp only [hc, h_loc_2581] at grading_compatibility_of_conjugation
  rw [weighted_sum_difference_formula] at grading_compatibility_of_conjugation
  have hxx : x - √x + √x = x := by ring
  rw [hxx] at grading_compatibility_of_conjugation
  have height_linear_forms_le := partial_sum_le_forward_difference map_polynomial_family_comp h_ne_zero_1195 x (√x) hx0 hh
  have hlo := backward_difference_le_partial_sum map_polynomial_family_comp h_ne_zero_1195 x (√x) hh hxh
  have hg : ∀ n, (∑ j ∈ S, w j * c j n).re = map_polynomial_family_comp n := fun n => by rw [h_arg_7209]
  simp only [hg, ← h_arg_11858]
  set l := ∑ j ∈ S, Real.log (Q j) with h_arg_66
  set A := ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) with h_arg_14139
  set M := ∑ j ∈ S, (m j : ℝ) with h_arg_5284
  set Z := logarithmic_error_term l A M (2 * (√x + 1)) with h_arg_7554
  set ψ := ∑ n ∈ Finset.Iic ⌊x⌋₊, map_polynomial_family_comp n with h_loc_18013
  have int_109 : 0 ≤ Z := logarithmic_bound_nonneg l A M _ hl hA h_loc_12930 (by linarith)
  have det_eq_weight_two_minor : √x ≤ √(x + √x) := Real.sqrt_le_sqrt (by linarith)
  have exh_100 : Real.log x ≤ Real.log (x + √x) := Real.log_le_log (by linarith) (by linarith)
  set subgroup_coefficient_ring := √(x + √x) * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log (x + √x) + 1) +
    A * (Real.log (x + √x) + 3 / 2) with h_loc_19980
  have weight_le : √x * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log x + 1) +
      A * (Real.log x + 3 / 2) ≤ subgroup_coefficient_ring := by
    nlinarith [mul_le_mul_of_nonneg_right det_eq_weight_two_minor int_109, mul_le_mul_of_nonneg_left exh_100 h_loc_12930,
      mul_le_mul_of_nonneg_left exh_100 hA]
  have h_le_1150 := mul_le_mul_of_nonneg_left weight_le hω
  have shifted_commutator_sandwich_eq_zero := abs_le.mp key
  have mul_106 := abs_le.mp grading_compatibility_of_conjugation
  have hU : ψ ≤ μ * (x + √x / 2 - 3 / 2) + ω * subgroup_coefficient_ring := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [shifted_commutator_sandwich_eq_zero.2, height_linear_forms_le]
  have hL : μ * (x - √x + √x / 2 - 3 / 2) - ω * (√x * Z + 4 * (l + 3 * A + 3 * M) +
      M * (Real.log x + 1) + A * (Real.log x + 3 / 2)) ≤ ψ := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [mul_106.1, hlo]
  have h_loc_18298 : μ ≤ ω * M := (le_abs_self μ).trans h_le_122
  have hm1 := mul_le_mul_of_nonneg_right h_loc_18298 (by linarith : (0 : ℝ) ≤ √x / 2 + 3 / 2)
  have par_101 := mul_le_mul_of_nonneg_right h_loc_18298 (by linarith : (0 : ℝ) ≤ √x / 2 - 3 / 2)
  have h_le_1914 : 0 ≤ ω * M := mul_nonneg hω h_loc_12930
  have hP : subgroup_coefficient_ring + M * (√x / 2 + 3 / 2) ≤ real_scale_function l A M x := by
    unfold real_scale_function
    rw [← h_arg_7554]
    linarith
  have hP' := mul_le_mul_of_nonneg_left hP hω
  rw [abs_le]
  constructor
  · linarith [hL, hm1, h_le_1150, hP']
  · linarith [hU, par_101, h_le_1914, hP']

end ComplexLogIntegrals
end Deduction_1
