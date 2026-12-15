import Mathlib
import P.MetricDifferentialCondition_M79220

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.ComplexDifferentiation_1

open Metric Filter Function Complex

noncomputable def finite_of_map_and_ker (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem periodic_complex_extension (f : ℂ → ℂ) (hper : ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, f (u + 1) = f u) :
    Periodic (finite_of_map_and_ker f) 1 := by
  intro u
  have has_fderiv_at_im_of_has_deriv_at : (u + 1).im = u.im := by simp
  unfold finite_of_map_and_ker
  rw [has_fderiv_at_im_of_has_deriv_at]
  split_ifs with h
  · exact hper u h
  · rfl

theorem compatible_function_apply (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ EllipticFunctionArithmetic.matrix_point_compatibility) : finite_of_map_and_ker f u = f u := by
  have h : 0 < u.im := hu
  simp [finite_of_map_and_ker, h]

theorem differentiable_at_complex_extension (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f EllipticFunctionArithmetic.matrix_point_compatibility) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (finite_of_map_and_ker f) u := by
  have hopen : IsOpen EllipticFunctionArithmetic.matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im
  have hmem : EllipticFunctionArithmetic.matrix_point_compatibility ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v wed_100
  exact compatible_function_apply f wed_100

theorem norm_periodic_extension_le (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, f (u + 1) = f u)
    (hb : ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖finite_of_map_and_ker f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := periodic_complex_extension f hper
    have e1 : finite_of_map_and_ker f (u - (⌊u.re⌋ : ℤ) * 1) = finite_of_map_and_ker f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have wed_100 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have h_loc_2530 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [wed_100]; exact h
    rw [compatible_function_apply f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [h_loc_2530, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [finite_of_map_and_ker, h]

end EllipticFunctionArithmetic.I.ComplexDifferentiation_1

namespace EllipticFunctionArithmetic.I

open Metric Filter Function Complex EllipticFunctionArithmetic.I.ComplexDifferentiation_1

theorem matrix_differential_criterion : EllipticFunctionArithmetic.I.MatrixDifferential_1.metric_differential_condition_1 := by
  intro f K hf hper hb
  have hp := periodic_complex_extension f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have h_lt_381 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (finite_of_map_and_ker f) z := by
    filter_upwards [h_lt_381] with z hz
    exact differentiable_at_complex_extension f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (finite_of_map_and_ker f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using norm_periodic_extension_le f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (finite_of_map_and_ker f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have tangent_size_one_of_height_axioms : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases tan_101 : q = 0
    · subst tan_101
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have has_fderiv_at_im_of_has_deriv_at : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have exh_100 : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr tan_101) tangent_size_one_of_height_axioms
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero tan_101
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (differentiable_at_complex_extension f hf has_fderiv_at_im_of_has_deriv_at)
  · intro u hu
    rw [EllipticFunctionArithmetic.eval_product_eq_q_param, Periodic.eq_cuspFunction one_ne_zero hp, compatible_function_apply f hu]

end EllipticFunctionArithmetic.I
