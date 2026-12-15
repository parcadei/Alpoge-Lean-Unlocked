import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.WeightedSeriesTerm_M01456
import P.ExistsUniformLatticeSumBound_M67446
import P.SummableWeightedZeroOrders_M63569
import P.IntegrableExpKernelDiv_M96723
import P.IntegralLseriesMulKernel_M34696
import P.RationalBoxApproximationOfCoordinates_M55777
import P.DerivOfPowMulExp_M52487

namespace Deduction_1
namespace Core

open Complex MeasureTheory

theorem explicit_kernel_sum_formula (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : dirichlet_series_bound F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) =
      (m : ℂ) * (complex_exp_kernel x 1 + complex_exp_kernel x 0) - (a : ℂ) * ∑' k : ℕ, complex_exp_kernel x (-(2 * (k : ℂ))) -
        (b : ℂ) * ∑' k : ℕ, complex_exp_kernel x (-(2 * (k : ℂ) + 1)) - exists_uniform_lattice_sum_bound_1 F (complex_exp_kernel x) := by
  obtain ⟨hd, hgr, hz, -, hc, exh_100⟩ := hF
  have hG : complex_exponential_condition F := hgr
  have twisted_real_part_cosine_bound : ∀ t : ℝ, (2 + (t : ℂ) * I).re = 2 := fun t => by simp
  have h_loc_17868 : ∀ t : ℝ, LSeries c (2 + t * I) =
      weighted_series_term_1 m a b Q (2 + t * I) - logDeriv F (2 + t * I) := by
    intro t
    rw [exh_100 _ (by rw [twisted_real_part_cosine_bound t]; norm_num)]
    ring
  let pair_eq_code_of_equality : ℝ → ℂ := fun t => complex_exp_kernel x (2 + t * I)
  let symmetric_shear_conjugation : ℝ → ℂ := fun t => complex_exp_kernel x (2 + t * I) / (2 + t * I - 0)
  let g1 : ℝ → ℂ := fun t => complex_exp_kernel x (2 + t * I) / (2 + t * I - 1)
  let h0 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((0 : ℕ) : ℂ)) * complex_exp_kernel x (2 + t * I)
  let h1 : ℝ → ℂ := fun t => logDeriv Gammaℝ (2 + t * I + ((1 : ℕ) : ℂ)) * complex_exp_kernel x (2 + t * I)
  let com_109 : ℝ → ℂ := fun t => logDeriv F (2 + t * I) * complex_exp_kernel x (2 + t * I)
  have ist_101 : Integrable symmetric_shear_conjugation := supported_on.integrable_exp_kernel_div x hx 0 (by norm_num)
  have ite_101 : Integrable g1 := supported_on.integrable_exp_kernel_div x hx 1 (by norm_num)
  have ite_102 : Integrable pair_eq_code_of_equality := supported_on.integrable_vertical_exp_kernel x hx
  have fou_104 : Integrable h0 := supported_on.integrable_gamma_log_deriv_kernel x hx 0 (by norm_num)
  have iterate_five_apply : Integrable h1 := supported_on.integrable_gamma_log_deriv_kernel x hx 1 le_rfl
  have iterate_six_apply : Integrable com_109 := supported_on.integrable_log_derivative_kernel F hd hG hz x hx
  have v1 : ∫ t, symmetric_shear_conjugation t = 2 * Real.pi * complex_exp_kernel x 0 := supported_on.integral_complex_exp_kernel_div x hx 0 (by norm_num)
  have v2 : ∫ t, g1 t = 2 * Real.pi * complex_exp_kernel x 1 := supported_on.integral_complex_exp_kernel_div x hx 1 (by norm_num)
  have v3 : ∫ t, pair_eq_code_of_equality t = 0 := supported_on.integral_complex_exp_kernel_eq_zero x hx
  have le_mul_pow_succ_of_div_le : ∫ t, h0 t = -(2 * Real.pi) * ∑' k : ℕ, complex_exp_kernel x (-(2 * (k : ℂ) + ((0 : ℕ) : ℂ))) :=
    supported_on.gamma_integral_eq_kernel_series x hx 0 (by norm_num)
  have integer_height_one_prime : ∫ t, h1 t = -(2 * Real.pi) * ∑' k : ℕ, complex_exp_kernel x (-(2 * (k : ℂ) + ((1 : ℕ) : ℂ))) :=
    supported_on.gamma_integral_eq_kernel_series x hx 1 le_rfl
  have v6 : ∫ t, com_109 t = 2 * Real.pi * exists_uniform_lattice_sum_bound_1 F (complex_exp_kernel x) :=
    supported_on.integral_log_derivative_kernel F hd hG hz x hx
  have e : ∀ t : ℝ, LSeries c (2 + t * I) * complex_exp_kernel x (2 + t * I) =
      (m : ℂ) * symmetric_shear_conjugation t + (m : ℂ) * g1 t + ((Real.log Q : ℂ) / 2) * pair_eq_code_of_equality t +
        ((a : ℂ) * h0 t + (b : ℂ) * h1 t) - com_109 t := by
    intro t
    simp only [pair_eq_code_of_equality, symmetric_shear_conjugation, g1, h0, h1, com_109]
    rw [h_loc_17868 t]
    unfold weighted_series_term_1
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    ring
  have hP := supported_on.integral_lseries_mul_kernel c ((a + b : ℕ) : ℝ) hc x hx
  simp_rw [e] at hP
  have derivation_coordinate_eq_sum : Integrable (fun t => (m : ℂ) * symmetric_shear_conjugation t) := ist_101.const_mul _
  have deriv_eq_sub_base_value : Integrable (fun t => (m : ℂ) * g1 t) := ite_101.const_mul _
  have tensor_valuation_bound : Integrable (fun t => ((Real.log Q : ℂ) / 2) * pair_eq_code_of_equality t) := ite_102.const_mul _
  have coordinate_ratio_bound : Integrable (fun t => (a : ℂ) * h0 t) := fou_104.const_mul _
  have h_loc_22924 : Integrable (fun t => (b : ℂ) * h1 t) := iterate_five_apply.const_mul _
  have h_integrable_67 : Integrable (fun t => (m : ℂ) * symmetric_shear_conjugation t + (m : ℂ) * g1 t) := derivation_coordinate_eq_sum.add deriv_eq_sub_base_value
  have h_integrable_78 : Integrable (fun t => (m : ℂ) * symmetric_shear_conjugation t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * pair_eq_code_of_equality t) := h_integrable_67.add tensor_valuation_bound
  have h_integrable_18 : Integrable (fun t => (a : ℂ) * h0 t + (b : ℂ) * h1 t) := coordinate_ratio_bound.add h_loc_22924
  have h_integrable_6 : Integrable (fun t => (m : ℂ) * symmetric_shear_conjugation t + (m : ℂ) * g1 t +
      ((Real.log Q : ℂ) / 2) * pair_eq_code_of_equality t + ((a : ℂ) * h0 t + (b : ℂ) * h1 t)) := h_integrable_78.add h_integrable_18
  rw [integral_sub h_integrable_6 iterate_six_apply, integral_add h_integrable_78 h_integrable_18, integral_add h_integrable_67 tensor_valuation_bound, integral_add derivation_coordinate_eq_sum deriv_eq_sub_base_value,
    integral_add coordinate_ratio_bound h_loc_22924, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, v1, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6] at hP
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hP
  apply mul_left_cancel₀ hpi
  rw [← hP]
  ring

end Core
end Deduction_1
