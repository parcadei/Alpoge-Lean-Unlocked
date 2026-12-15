import P.ModelLiftingPrinciples_M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.PolynomialLinearAlgebra_1.Order.SmoothComplexMap

open Hyperbolic_1 (analytic_differential_hypothesis_1 directional_derivative)

private def complex_differential_value (a : ℂ → ℂ →L[ℝ] ℝ) (t : ℂ) : ℂ := (a t 1 : ℂ) - I * (a t I)

private theorem real_part_mul_eq_form (a : ℂ → ℂ →L[ℝ] ℝ) (t v : ℂ) : (complex_differential_value a t * v).re = a t v := by
  have wed_100 : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  have : a t v = v.re * a t 1 + v.im * a t I := by
    rw [congrArg (a t) wed_100, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, complex_differential_value]
  simp [Complex.mul_re]
  ring

private theorem cont_diff_complex_form {a : ℂ → ℂ →L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) : ContDiff ℝ 1 (complex_differential_value a) := by
  unfold complex_differential_value
  have h1 : ContDiff ℝ 1 (fun t => (a t 1 : ℂ)) := ofRealCLM.contDiff.comp (ha.clm_apply contDiff_const)
  have h2 : ContDiff ℝ 1 (fun t => (a t I : ℂ)) := ofRealCLM.contDiff.comp (ha.clm_apply contDiff_const)
  exact h1.sub (contDiff_const.mul h2)

private theorem imaginary_directional_derivative {a : ℂ → ℂ →L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) (t : ℂ) :
    (directional_derivative (complex_differential_value a) t 1).im = -form_component a t / 2 := by
  have hd : DifferentiableAt ℝ a t := (ha.differentiable one_ne_zero) t
  have happ : ∀ u : ℂ, HasFDerivAt (fun w => (a w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ a t))) t := fun u =>
    ofRealCLM.hasFDerivAt.comp t ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp t hd.hasFDerivAt)
  have h := (happ 1).sub ((happ I).const_mul I)
  have hg : fderiv ℝ (complex_differential_value a) t = _ := h.fderiv
  simp only [directional_derivative, hg, form_component]
  simp [Complex.div_ofNat_im]
  ring

private theorem directional_derivative_affine {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (c : ℂ) (ρ : ℝ) (z : ℂ) :
    directional_derivative (fun w => g (c + ρ • w)) z 1 = ρ * directional_derivative g (c + ρ • z) 1 := by
  have hd : DifferentiableAt ℝ g (c + ρ • z) := (hg.differentiable one_ne_zero) _
  have hl : HasFDerivAt (fun w : ℂ => c + ρ • w) (ρ • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul ρ).const_add c
  have h : fderiv ℝ (fun w => g (c + ρ • w)) z = (fderiv ℝ g (c + ρ • z)).comp (ρ • ContinuousLinearMap.id ℝ ℂ) :=
    (hd.hasFDerivAt.comp z hl).fderiv
  simp only [directional_derivative, h]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

theorem form_component_eq_circle_integral (hG : analytic_differential_hypothesis_1) {a : ℂ → ℂ →L[ℝ] ℝ} (ha : ContDiff ℝ 1 a) (c : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in ball c ρ, form_component a t = ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap c ρ θ) (deriv (circleMap c ρ) θ) := by
  set g := complex_differential_value a with h_arg_11927
  have hg : ContDiff ℝ 1 g := cont_diff_complex_form ha
  set F : ℂ → ℂ := fun t => directional_derivative g t 1 with hF
  have hFc : Continuous F := by
    have h := hg.continuous_fderiv one_ne_zero
    simp only [hF, directional_derivative]
    fun_prop
  have differential_eq := hG.2 (fun w => g (c + ρ • w)) fun z _ =>
    (hg.comp (contDiff_const.add (contDiff_id.const_smul ρ))).contDiffAt
  simp only [directional_derivative_affine hg c ρ] at differential_eq
  have h_loc_876 : ∫ z in ball (0 : ℂ) 1, (ρ : ℂ) * F (c + ρ • z) = (ρ : ℂ)⁻¹ * ∫ t in ball c ρ, F t := by
    rw [integral_const_mul]
    have hs := Measure.setIntegral_comp_smul_of_pos volume (fun x => F (c + x)) (ball (0 : ℂ) 1) hρ
    rw [hs, smul_unitBall_of_pos hρ, Complex.finrank_real_complex]
    have trace_bound_of_entry_bounds : ∫ x in ball (0 : ℂ) ρ, F (c + x) = ∫ t in ball c ρ, F t := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      rw [← integral_add_left_eq_self c (μ := volume) (f := (ball c ρ).indicator F)]
      congr 1
      ext x
      simp only [indicator, mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left]
    rw [trace_bound_of_entry_bounds, Complex.real_smul]
    push_cast
    field_simp
  have key : (ρ : ℂ)⁻¹ * ∫ t in ball c ρ, F t =
      Real.pi * Real.circleAverage (fun z => g (c + ρ • z) * z) 0 1 := by
    rw [← h_loc_876]; exact differential_eq
  set H : ℝ → ℂ := fun θ => g (c + ρ • circleMap 0 1 θ) * circleMap 0 1 θ with hH
  have h_loc_1738 : Continuous H := by
    have := hg.continuous
    simp only [hH]
    fun_prop
  rw [Real.circleAverage_def] at key
  have h_mem_1399 : IntegrableOn F (ball c ρ) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall
  have hL : ∫ t in ball c ρ, form_component a t = -2 * (∫ t in ball c ρ, F t).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm h_mem_1399, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    simp only [hF, Complex.imCLM_apply]
    rw [imaginary_directional_derivative ha t]
    ring
  have hR : ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap c ρ θ) (deriv (circleMap c ρ) θ) =
      -ρ * (∫ θ in (0 : ℝ)..2 * Real.pi, H θ).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (h_loc_1738.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.imCLM_apply, hH]
    rw [deriv_circleMap, ← real_part_mul_eq_form]
    have h1 : circleMap c ρ θ = c + ρ • circleMap 0 1 θ := by
      simp [circleMap, Complex.real_smul]
    have h2 : circleMap 0 ρ θ = (ρ : ℂ) * circleMap 0 1 θ := by simp [circleMap]
    rw [h1, h2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hA : ∫ t in ball c ρ, F t = ρ * (Real.pi * ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, H θ)) := by
    rw [← key, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hρ.ne'), one_mul]
  rw [hL, hR, hA]
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  field_simp

end w_arith.PolynomialLinearAlgebra_1.Order.SmoothComplexMap
