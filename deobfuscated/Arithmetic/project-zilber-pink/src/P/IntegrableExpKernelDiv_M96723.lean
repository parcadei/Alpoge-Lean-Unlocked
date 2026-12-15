import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.ComplexPowerDifferenceFormula_M40338
import P.RpowThreeEqCube_M21178
import P.IntegrableVerticalExpKernel_M73716

namespace Deduction_1
namespace Core
namespace supported_on

open Complex Filter Topology MeasureTheory

theorem integral_complex_exp_kernel_eq_zero (x : ℝ) (hx : 2 ≤ x) : ∫ t : ℝ, complex_exp_kernel x (2 + t * I) = 0 := by
  have h := complex_kernel_eq_real_kernel x hx 1 one_pos
  simp only [ofReal_one, one_cpow, one_mul] at h
  rw [h]
  simp [real_exp_kernel]

theorem integrable_exp_kernel_div (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => complex_exp_kernel x (2 + t * I) / (2 + t * I - ρ)) := by
  have hδ : 0 < 2 - ρ.re := by linarith
  have eva_108 : ∀ t : ℝ, 2 - ρ.re ≤ ‖2 + t * I - ρ‖ := by
    intro t
    have h := Complex.re_le_norm (2 + t * I - ρ)
    simpa using h
  have h_ne_zero_207 : ∀ t : ℝ, 2 + t * I - ρ ≠ 0 := by
    intro t h
    have := eva_108 t
    rw [h, norm_zero] at this
    linarith
  refine ((integrable_vertical_exp_kernel x hx).norm.div_const (2 - ρ.re)).mono' ?_ ?_
  · simp_rw [div_eq_mul_inv]
    exact (integrable_vertical_exp_kernel x hx).aestronglyMeasurable.mul
      ((Continuous.inv₀ (by fun_prop) h_ne_zero_207).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (eva_108 t)

private lemma theta_exponent_re (ρ : ℂ) (t : ℝ) : (ρ - (2 + t * I) - 1).re = ρ.re - 3 := by
  simp
  ring

private lemma integral_complex_power_eq_reciprocal (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (ρ - (2 + t * I) - 1) = 1 / (2 + t * I - ρ) := by
  rw [integral_Ioi_cpow_of_lt (by rw [theta_exponent_re]; linarith) one_pos]
  rw [show ρ - (2 + t * I) - 1 + 1 = -(2 + t * I - ρ) by ring]
  simp only [ofReal_one, one_cpow]
  rw [neg_div, ← div_neg]
  ring

theorem integral_complex_exp_kernel_div (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, complex_exp_kernel x (2 + t * I) / (2 + t * I - ρ) = 2 * Real.pi * complex_exp_kernel x ρ := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      complex_exp_kernel x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => ‖complex_exp_kernel x (2 + t * I)‖) := (integrable_vertical_exp_kernel x hx).norm
    have hh : Integrable (fun u : ℝ => u ^ (ρ.re - 3)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hh).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => complex_exp_kernel x (2 + z.1 * I))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
        (integrable_vertical_exp_kernel x hx).aestronglyMeasurable.comp_fst
      have h2 : Measurable (fun z : ℝ × ℝ => (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)) := by
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))),
          z.2 ∈ Set.Ioi (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      have h_loc_8439 : (0 : ℝ) < z.2 := lt_trans one_pos hz
      show ‖complex_exp_kernel x (2 + z.1 * I) * (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)‖ ≤
        ‖complex_exp_kernel x (2 + z.1 * I)‖ * z.2 ^ (ρ.re - 3)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h_loc_8439, theta_exponent_re]
  have rational_function_derivation_identity : (∫ t : ℝ, complex_exp_kernel x (2 + t * I) / (2 + t * I - ρ)) =
      ∫ t : ℝ, ∫ u in Set.Ioi (1 : ℝ), complex_exp_kernel x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) := by
    congr 1
    ext t
    rw [integral_const_mul, integral_complex_power_eq_reciprocal ρ hρ t, mul_one_div]
  have rat_func_derivation_identity : ∀ u ∈ Set.Ioi (1 : ℝ),
      (∫ t : ℝ, complex_exp_kernel x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1)) =
        2 * Real.pi * ((real_exp_kernel x u : ℂ) * (u : ℂ) ^ (ρ - 1)) := by
    intro u hu
    have h_loc_19033 : (0 : ℝ) < u := lt_trans one_pos hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast h_loc_19033.ne'
    have h_loc_24996 : ∀ t : ℝ, complex_exp_kernel x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) =
        (u : ℂ) ^ (ρ - 1) * ((u : ℂ) ^ (-(2 + t * I)) * complex_exp_kernel x (2 + t * I)) := by
      intro t
      rw [show ρ - (2 + t * I) - 1 = (ρ - 1) + -(2 + t * I) by ring, cpow_add _ _ hu0]
      ring
    simp_rw [h_loc_24996]
    rw [integral_const_mul, complex_kernel_eq_real_kernel x hx u h_loc_19033]
    ring
  have hW : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 x, (real_exp_kernel x u : ℂ) * (u : ℂ) ^ (ρ - 1) = 0 := by
    intro u ⟨hu1, hu2⟩
    have h_loc_24253 : x < u := by
      by_contra h
      exact hu2 ⟨hu1, not_lt.mp h⟩
    have : real_exp_kernel x u = 0 := by
      unfold real_exp_kernel
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Set.mem_Ioi] at hu1; linarith)
    simp [this]
  rw [rational_function_derivation_identity, integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi rat_func_derivation_identity,
    integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hW,
    complex_exp_kernel, intervalIntegral.integral_of_le (by linarith)]

end supported_on
end Core
end Deduction_1
