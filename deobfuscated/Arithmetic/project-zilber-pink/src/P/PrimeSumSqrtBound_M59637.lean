import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.LogarithmicWeight_M07229

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

private lemma explicit_log_estimate (l n s L t u K A B : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hs : 54.7 ≤ s) (coefficient_norm_4 : 7.95 ≤ L) (hL2 : L ≤ 0.2 * s) (exc_101 : 0 ≤ t) (ht : t * t = s)
    (hu : u ≤ s) (hK : 2.77 ≤ K) (h_ne_zero_861 : 0 ≤ A) (hA : A ≤ L) (hB0 : 0 ≤ B)
    (hB : B ≤ L / K - 1) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * u * L)) / L +
      33 * n + 2 / 25 * n * s +
      (4 / 25 * l + 3 / 10 * n) * (4 * s / L + 2 * t / K) +
      (5 / 2 * l + 8 * n + 6) * (8 * s / L ^ 2 + 2 * t / K ^ 2) +
      11 / 5 * n * u + (l + n + 1) * (A / 50 + 16 / 5 * B + 20 / K) + 3 ≤
    3 / 2 * s * (l + n * L) := by
  have h_loc_11313 : 0 < L := by linarith
  have h_loc_13761 : 0 < K := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K⁻¹ := ⟨_, rfl⟩
  have h_loc_4295 : L * m = 1 := by rw [hm]; exact mul_inv_cancel₀ h_loc_11313.ne'
  have h_le_2489 : K * k = 1 := by rw [hk]; exact mul_inv_cancel₀ h_loc_13761.ne'
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.mpr h_loc_11313.le
  have matrix_comparison_of_local_data : 0 ≤ k := by rw [hk]; exact inv_nonneg.mpr h_loc_13761.le
  have hm1 : m * 7.95 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left coefficient_norm_4 hm0, h_loc_4295]
  have val_151 : k * 2.77 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hK matrix_comparison_of_local_data, h_le_2489]
  have par_101 : m ^ 2 * 63.2025 ≤ 1 := by nlinarith only [hm1, hm0]
  have valuation_condition_of_analytic_hypotheses : k ^ 2 * 7.6729 ≤ 1 := by nlinarith only [val_151, matrix_comparison_of_local_data]
  have hB' : B ≤ L * k - 1 := by rw [hk, ← div_eq_mul_inv]; exact hB
  have f1 : s * L * m = s := by rw [mul_assoc, h_loc_4295, mul_one]
  have f2 : L ^ 2 * m = L := by rw [sq, mul_assoc, h_loc_4295, mul_one]
  have joint_observable_some_none : s * L ^ 2 * m = s * L := by rw [mul_assoc, f2]
  have h_loc_14114 : u * L * m = u := by rw [mul_assoc, h_loc_4295, mul_one]
  have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_left hm1 hs0
  have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left par_101 hs0
  have bracket_eq_zero_of_fixed := mul_le_mul_of_nonneg_left val_151 exc_101
  have bracket_map_of_fixed_vector := mul_le_mul_of_nonneg_left valuation_condition_of_analytic_hypotheses exc_101
  have measure_bound_at_eight := mul_le_mul_of_nonneg_left val_151 h_loc_11313.le
  have h_loc_22368 := mul_le_mul_of_nonneg_left coefficient_norm_4 hs0
  have mem_base_of_mem_dvr_localizations : t * 7.39 ≤ s := by nlinarith only [sq_nonneg (t - 7.39), ht, hs]
  have g1 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have g2 : 0 ≤ s * m ^ 2 := mul_nonneg hs0 (sq_nonneg m)
  have lift_compatibility_of_intertwining : 0 ≤ t * k := mul_nonneg exc_101 matrix_comparison_of_local_data
  have level_subgroup_of_matrix_and_polynomial : 0 ≤ t * k ^ 2 := mul_nonneg exc_101 (sq_nonneg k)
  obtain ⟨SubspaceDivisorData, h_le_1259⟩ : ∃ c : ℝ, c = s * (4 / 25 * L + 5 / 2) * m + (L ^ 2 / 50 + 16 / 5 * L + 20) * m +
      4 / 25 * (4 * s * m + 2 * t * k) + 5 / 2 * (8 * s * m ^ 2 + 2 * t * k ^ 2) +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨PeriodGrowthBounds, h_le_1542⟩ : ∃ c : ℝ, c = (s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) +
      (L ^ 2 / 50 + 16 / 5 * L + 20) + (7 / 5 * s + 2 * u * L)) * m + 33 + 2 / 25 * s +
      3 / 10 * (4 * s * m + 2 * t * k) + 8 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + 11 / 5 * u +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨C0, analytic_geometry⟩ : ∃ c : ℝ, c = (s * 6 + (L ^ 2 / 50 + 16 / 5 * L + 20)) * m +
      6 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + (A / 50 + 16 / 5 * B + 20 * k) + 3 := ⟨_, rfl⟩
  have block_diagonal_adjoint : SubspaceDivisorData ≤ 3 / 2 * s := by
    rw [h_le_1259]; linarith
  have recursive_bound_iff_norm_le : PeriodGrowthBounds + C0 ≤ 3 / 2 * s * L := by
    rw [h_le_1542, analytic_geometry]; linarith
  have exi_122 : 0 ≤ C0 := by
    rw [analytic_geometry]; linarith
  have form_nonneg_of_mem : 0 ≤ n := by linarith
  have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left block_diagonal_adjoint hl
  have definable_formula_exists_arrays := mul_le_mul_of_nonneg_left recursive_bound_iff_norm_le form_nonneg_of_mem
  have eva_104 := mul_le_mul_of_nonneg_right hn exi_122
  calc _ = l * SubspaceDivisorData + n * PeriodGrowthBounds + C0 := by rw [h_le_1259, h_le_1542, analytic_geometry, hm, hk]; ring
    _ ≤ 3 / 2 * s * (l + n * L) := by linarith   only [bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104]

theorem prime_sum_sqrt_bound (l n x : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n) (hx : 3000 ≤ x) :
    logarithmic_weight_1 l n x ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs : 54.7 ≤ √x := by nlinarith
  have h_loc_5194 := Real.log_two_gt_d9
  have hK : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have coefficient_norm_4 : 7.95 ≤ Real.log x := by
    have h_le_1678 : Real.log 3000 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hp : Real.log ((2 : ℝ) ^ 115) ≤ Real.log ((3000 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hp
    push_cast at hp
    linarith
  have exc_101 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h_loc_4800 : x ^ (1 / 4 : ℝ) * 7.39 ≤ √x := by
    nlinarith only [sq_nonneg (x ^ (1 / 4 : ℝ) - 7.39), ht, hs]
  have h_le_7039 : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have h_lt_269 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_loc_6864 : Real.log (x ^ (1 / 4 : ℝ)) * Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)) - 1)
    rw [Real.exp_sub, Real.exp_log h_lt_269] at h
    rw [← le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he := Real.exp_one_gt_d9
  have h_loc_6654 : 0 ≤ Real.log (x ^ (1 / 4 : ℝ)) := by linarith
  have hL2 : Real.log x ≤ 0.2 * √x := by
    have := mul_le_mul_of_nonneg_left he.le h_loc_6654
    linarith
  have hu : x ^ (1 / 3 : ℝ) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_loc_7200 : 2.77 ≤ Real.log 16 := by rw [hK]; linarith
  have h_ne_zero_861 : 0 ≤ Real.log (x / 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hA : Real.log (x / 16) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  have hKL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hB0 : 0 ≤ Real.log (Real.log x / Real.log 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (Real.log x / Real.log 16) ≤ Real.log x / Real.log 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  unfold logarithmic_weight_1
  exact explicit_log_estimate l n (√x) (Real.log x) (x ^ (1 / 4 : ℝ)) (x ^ (1 / 3 : ℝ))
    (Real.log 16) (Real.log (x / 16)) (Real.log (Real.log x / Real.log 16)) hl hn hs coefficient_norm_4 hL2
    exc_101 ht hu h_loc_7200 h_ne_zero_861 hA hB0 hB

end ComplexLogIntegrals
end Deduction_1
