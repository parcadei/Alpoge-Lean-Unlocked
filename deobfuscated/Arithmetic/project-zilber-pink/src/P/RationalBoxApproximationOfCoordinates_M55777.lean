import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.ComplexPowerDifferenceFormula_M40338
import P.RpowThreeEqCube_M21178
import P.IntegrableExpKernelDiv_M96723
import P.SummableNormExpKernelParity_M64313
import P.LogDerivRealGamma_M29839

namespace Deduction_1
namespace Core
namespace supported_on

open Complex Filter Topology MeasureTheory

private lemma rpow_three_halves_eq_mul_sqrt (a : ℝ) (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def coordinate_valuation_data (r k : ℕ) (t : ℝ) : ℂ :=
  (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + (2 + t * I + r))) / 2

private noncomputable def rational_box_approximation_of_coordinates (x : ℝ) (r k : ℕ) (t : ℝ) : ℂ :=
  coordinate_valuation_data r k t * complex_exp_kernel x (2 + t * I)

private noncomputable def derivation_pairing (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (x ^ 3 + 9 * x) * ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * (√(1 + |t|) / (1 + t ^ 2)))

private lemma norm_valuation_term_le (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖coordinate_valuation_data r k t‖ ≤ (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|) := by
  set z : ℂ := 2 * (k : ℂ) + (2 + t * I + r) with hz
  have twisted_real_part_cosine_bound : z.re = 2 * (k : ℝ) + 2 + r := by simp [hz]; ring
  have has_fderiv_at_im_of_has_deriv_at : z.im = t := by simp [hz]
  have h_le_3296 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_5812 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have h_loc_8439 : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [twisted_real_part_cosine_bound] at this
    simp at this
    linarith
  have matrix_comparison_of_local_data : (k : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : coordinate_valuation_data r k t = ((r : ℂ) + t * I) / (2 * ((k : ℂ) + 1) * z) := by
    unfold coordinate_valuation_data
    rw [← hz]
    field_simp
    rw [hz]
    ring
  have hnk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnum : ‖(r : ℂ) + t * I‖ ≤ 1 + |t| := by
    calc ‖(r : ℂ) + t * I‖ ≤ ‖(r : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = r + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
      _ ≤ 1 + |t| := by linarith
  have hn2 : ‖z‖ ^ 2 = (2 * (k : ℝ) + 2 + r) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at]; ring
  rw [heq, norm_div, norm_mul, norm_mul, hnk, Complex.norm_two,
    rpow_three_halves_eq_mul_sqrt _ (by positivity)]
  set a : ℝ := (k : ℝ) + 1 with ha
  set u : ℝ := |t| with hu
  have harnack_imaginary_part : 1 ≤ a := by rw [ha]; linarith
  have hu0 : 0 ≤ u := abs_nonneg t
  have height_pair_one : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  set p : ℝ := √(1 + u) with hp
  set q : ℝ := √a with hq
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have rat_norm_inv_two_le_one : q ^ 2 = a := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have tan_101 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have form_nonneg_of_mem : 0 < ‖z‖ := norm_pos_iff.mpr h_loc_8439
  have hnorm : 0 ≤ ‖(r : ℂ) + t * I‖ := norm_nonneg _
  have hpq : p * q ≤ 2 * ‖z‖ := by
    have h1 : (p * q) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, rat_norm_inv_two_le_one, hn2, height_pair_one]
      nlinarith [sq_nonneg (u - a)]
    nlinarith [mul_pos hp0 tan_101]
  rw [div_le_iff₀ (by positivity)]
  calc ‖(r : ℂ) + t * I‖ ≤ p ^ 2 := by rw [hp2]; exact hnum
    _ ≤ (a * q)⁻¹ * p * (2 * a * ‖z‖) := by
      rw [show (a * q)⁻¹ * p * (2 * a * ‖z‖) = p * (2 * ‖z‖) / q by field_simp]
      rw [le_div_iff₀ tan_101]
      nlinarith [mul_le_mul_of_nonneg_left hpq hp0.le]

private lemma integrable_sqrt_growth_div_quadratic : Integrable (fun t : ℝ => √(1 + |t|) / (1 + t ^ 2)) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + ‖t‖) ^ (-((3 : ℝ) / 2)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul 2)
    ((Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), rpow_three_halves_eq_mul_sqrt _ (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set u : ℝ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have height_pair_one : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [height_pair_one]
  set p : ℝ := √(1 + u) with hp
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma pole_kernel_difference_formula (x : ℝ) (r k : ℕ) (t : ℝ) :
    rational_box_approximation_of_coordinates x r k t = (1 / (2 * ((k : ℂ) + 1))) * complex_exp_kernel x (2 + t * I) -
      complex_exp_kernel x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := by
  have h1 : (2 : ℂ) + t * I - (-(2 * (k : ℂ) + r)) = 2 * (k : ℂ) + (2 + t * I + r) := by ring
  rw [h1, show (1 : ℂ) / (2 * ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) / 2 by rw [div_div, mul_comm]]
  unfold rational_box_approximation_of_coordinates coordinate_valuation_data
  ring

private lemma neg_shift_re_lt_two (r k : ℕ) : (-(2 * (k : ℂ) + r)).re < 2 := by
  have h_le_3296 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_5812 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp
  linarith

private lemma integrable_shifted_pole_term (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) : Integrable (rational_box_approximation_of_coordinates x r k) := by
  have : rational_box_approximation_of_coordinates x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * complex_exp_kernel x (2 + t * I) -
      complex_exp_kernel x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (pole_kernel_difference_formula x r k)
  rw [this]
  exact ((integrable_vertical_exp_kernel x hx).const_mul _).sub
    (integrable_exp_kernel_div x hx _ (neg_shift_re_lt_two r k))

private lemma integral_eq_neg_two_pi_mul_kernel (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) :
    ∫ t, rational_box_approximation_of_coordinates x r k t = -(2 * Real.pi) * complex_exp_kernel x (-(2 * (k : ℂ) + r)) := by
  have : rational_box_approximation_of_coordinates x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * complex_exp_kernel x (2 + t * I) -
      complex_exp_kernel x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (pole_kernel_difference_formula x r k)
  rw [this, integral_sub ((integrable_vertical_exp_kernel x hx).const_mul _)
    (integrable_exp_kernel_div x hx _ (neg_shift_re_lt_two r k)), integral_const_mul,
    integral_complex_exp_kernel_eq_zero x hx, integral_complex_exp_kernel_div x hx _ (neg_shift_re_lt_two r k)]
  ring

private lemma norm_box_approximation_le (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖rational_box_approximation_of_coordinates x r k t‖ ≤ derivation_pairing x k t := by
  unfold rational_box_approximation_of_coordinates derivation_pairing
  calc ‖coordinate_valuation_data r k t * complex_exp_kernel x (2 + t * I)‖ = ‖coordinate_valuation_data r k t‖ * ‖complex_exp_kernel x (2 + t * I)‖ := norm_mul _ _
    _ ≤ ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|)) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) :=
      mul_le_mul (norm_valuation_term_le r hr k t) (norm_exp_kernel_vertical_le x hx t) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private lemma summable_inverse_three_halves :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma summable_derivation_pairing (x : ℝ) (t : ℝ) : Summable (fun k => derivation_pairing x k t) := by
  unfold derivation_pairing
  exact (summable_inverse_three_halves.mul_right _).mul_left _

private lemma integrable_derivation_pairing_series (x : ℝ) : Integrable (fun t => ∑' k, derivation_pairing x k t) := by
  have : (fun t => ∑' k, derivation_pairing x k t) = fun t => ((x ^ 3 + 9 * x) *
      ∑' k : ℕ, (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) * (√(1 + |t|) / (1 + t ^ 2)) := by
    funext t
    unfold derivation_pairing
    rw [tsum_mul_left, tsum_mul_right]
    ring
  rw [this]
  exact integrable_sqrt_growth_div_quadratic.const_mul _

private lemma exponential_kernel_gamma_term (x : ℝ) (r : ℕ) (t : ℝ) :
    HasSum (fun k => rational_box_approximation_of_coordinates x r k t) ((logDeriv Gammaℝ (2 + t * I + r) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2) * complex_exp_kernel x (2 + t * I)) := by
  have twisted_real_part_cosine_bound : 0 < (2 + t * I + (r : ℂ)).re := by
    have h_loc_5812 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp
    linarith
  exact (ComplexIntegration.has_sum_log_deriv_gamma_real _ twisted_real_part_cosine_bound).mul_right _

private lemma step_stable_of_endpoint_eq (x : ℝ) (r : ℕ) (t : ℝ) :
    logDeriv Gammaℝ (2 + t * I + r) * complex_exp_kernel x (2 + t * I) = ∑' k, rational_box_approximation_of_coordinates x r k t -
      ((Real.log Real.pi : ℂ) / 2 + (Real.eulerMascheroniConstant : ℂ) / 2) * complex_exp_kernel x (2 + t * I) := by
  rw [(exponential_kernel_gamma_term x r t).tsum_eq]
  ring

private lemma integrable_shifted_pole_series (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t => ∑' k, rational_box_approximation_of_coordinates x r k t) := by
  refine Integrable.mono' (integrable_derivation_pairing_series x) ?_ (ae_of_all _ fun t => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, rational_box_approximation_of_coordinates x r k t)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (integrable_shifted_pole_term x hx r k).1)
      (ae_of_all _ fun t => (exponential_kernel_gamma_term x r t).summable.hasSum.tendsto_sum_nat)
  · have hs : Summable (fun k => ‖rational_box_approximation_of_coordinates x r k t‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => norm_box_approximation_le x hx r hr k t)
        (summable_derivation_pairing x t)
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun k => norm_box_approximation_le x hx r hr k t) hs (summable_derivation_pairing x t))

theorem integrable_gamma_log_deriv_kernel (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t : ℝ => logDeriv Gammaℝ (2 + t * I + r) * complex_exp_kernel x (2 + t * I)) := by
  simp_rw [step_stable_of_endpoint_eq x r]
  exact (integrable_shifted_pole_series x hx r hr).sub ((integrable_vertical_exp_kernel x hx).const_mul _)

theorem gamma_integral_eq_kernel_series (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    ∫ t : ℝ, logDeriv Gammaℝ (2 + t * I + r) * complex_exp_kernel x (2 + t * I) =
      -(2 * Real.pi) * ∑' k : ℕ, complex_exp_kernel x (-(2 * (k : ℂ) + r)) := by
  simp_rw [step_stable_of_endpoint_eq x r]
  rw [integral_sub (integrable_shifted_pole_series x hx r hr) ((integrable_vertical_exp_kernel x hx).const_mul _),
    integral_const_mul, integral_complex_exp_kernel_eq_zero x hx, mul_zero, sub_zero]
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (fun k t => derivation_pairing x k t)
    (fun k => (integrable_shifted_pole_term x hx r k).1)
    (fun k => ae_of_all _ fun t => norm_box_approximation_le x hx r hr k t)
    (ae_of_all _ fun t => summable_derivation_pairing x t) (integrable_derivation_pairing_series x)
    (ae_of_all _ fun t => (exponential_kernel_gamma_term x r t).summable.hasSum)
  simp_rw [integral_eq_neg_two_pi_mul_kernel x hx r] at h
  exact h.unique (((summable_norm_exp_kernel_parity x hx r hr).of_norm).hasSum.mul_left _)

end supported_on
end Core
end Deduction_1
