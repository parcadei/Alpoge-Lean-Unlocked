module
public import P.WeightedLowerBoundLeOne_M89322
public import P.DivCeilMulMem_M38796
public import P.RealWeightKernel_M71284
public import P.ScaleFactor_M09715

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem prime_power_residue_family_condition.auxiliary_parameter_clamp_formula (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL : ℝ) (i : ℕ) (μ : ℝ) :
    prime_power_residue_family_condition.integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ =
      max (min (4 * max (RealMeasure_1.exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1 μ) e ((4 * j + 2) ^ 3) i - RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 := by
  unfold prime_power_residue_family_condition.integral_scale_term
  set x := RealMeasure_1.exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1 μ) e ((4 * j + 2) ^ 3) i - RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j with h_arg_1444
  set B := min (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318 μ) e ((4 * j + 2) ^ 3) i) 1 with h_arg_4920
  set C := min (20 / de * RealMeasure_1.exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL μ) e ((4 * j + 2) ^ 3) i) 1 with h_loc_13171
  have hB : B ≤ 1 := min_le_right _ _
  have hC : C ≤ 1 := min_le_right _ _
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * max x 0) 1 ≤ 0 := by
      rw [max_eq_right hx.le]
      simp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end com_125
