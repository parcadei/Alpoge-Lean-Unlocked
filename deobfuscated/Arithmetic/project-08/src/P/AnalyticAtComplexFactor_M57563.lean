module
public import P.Core_M10924

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology

open UpperHalfPlane hiding I
open scoped Manifold

private noncomputable def analytic_transform (z : ℂ) : ℂ := EisensteinSeries.E2 (ofComplex z)

private noncomputable def analytic_auxiliary_function (z : ℂ) : ℂ := ModularForm.E₄ (ofComplex z)

private noncomputable def analytic_transform_1 (z : ℂ) : ℂ := ModularForm.E₆ (ofComplex z)

private lemma has_deriv_at_of_complex {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (F ∘ ofComplex)
      (2 * Real.pi * I * Derivative.normalizedDerivOfComplex F (ofComplex z)) z := by
  have hd : DifferentiableAt ℂ (F ∘ ofComplex) z :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hF) z hz).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  convert hd.hasDerivAt using 1
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  field_simp

private lemma eisenstein_derivative_formula {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt analytic_transform (2 * Real.pi * I * ((analytic_transform z ^ 2 - analytic_auxiliary_function z) / 12)) z := by
  have h := has_deriv_at_of_complex E2_mdifferentiable hz
  rw [Derivative.normalizedDerivOfComplex_E₂] at h
  have h' : HasDerivAt analytic_transform _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, analytic_transform, analytic_auxiliary_function]
  ring

private lemma derivative_analytic_auxiliary {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt analytic_auxiliary_function (2 * Real.pi * I * ((analytic_transform z * analytic_auxiliary_function z - analytic_transform_1 z) / 3)) z := by
  have h := has_deriv_at_of_complex (F := ModularForm.E₄) ModularForm.E₄.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₄] at h
  have h' : HasDerivAt analytic_auxiliary_function _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, analytic_transform, analytic_auxiliary_function, analytic_transform_1]
  ring

private lemma derivative_analytic_transform {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt analytic_transform_1 (2 * Real.pi * I * ((analytic_transform z * analytic_transform_1 z - analytic_auxiliary_function z ^ 2) / 2)) z := by
  have h := has_deriv_at_of_complex (F := ModularForm.E₆) ModularForm.E₆.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₆] at h
  have h' : HasDerivAt analytic_transform_1 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, analytic_transform, analytic_auxiliary_function,
    analytic_transform_1]
  ring

private lemma analytic_discriminant_ne_zero {z : ℂ} : analytic_auxiliary_function z ^ 3 - analytic_transform_1 z ^ 2 ≠ 0 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  have h0 := ModularForm.discriminant_ne_zero (ofComplex z)
  intro h1
  apply h0
  rw [h]
  simp only [analytic_auxiliary_function, analytic_transform_1] at h1
  rw [h1, zero_div]



private noncomputable def analytic_numerator (z : ℂ) : ℂ :=
  -1728 * (2 * Real.pi * I) * analytic_auxiliary_function z ^ 2 * analytic_transform_1 z / (analytic_auxiliary_function z ^ 3 - analytic_transform_1 z ^ 2)

private noncomputable def analytic_denominator (z : ℂ) : ℂ :=
  -288 * (2 * Real.pi * I) ^ 2 * analytic_auxiliary_function z *
      (analytic_transform z * analytic_auxiliary_function z * analytic_transform_1 z - 3 * analytic_auxiliary_function z ^ 3 - 4 * analytic_transform_1 z ^ 2) /
    (analytic_auxiliary_function z ^ 3 - analytic_transform_1 z ^ 2)

private noncomputable def auxiliary_modular_function (z : ℂ) : ℂ :=
  -24 * (2 * Real.pi * I) ^ 3 *
      (3 * analytic_transform z ^ 2 * analytic_auxiliary_function z ^ 2 * analytic_transform_1 z - 18 * analytic_transform z * analytic_auxiliary_function z ^ 4 -
        24 * analytic_transform z * analytic_auxiliary_function z * analytic_transform_1 z ^ 2 + 95 * analytic_auxiliary_function z ^ 3 * analytic_transform_1 z +
        16 * analytic_transform_1 z ^ 3) /
    (analytic_auxiliary_function z ^ 3 - analytic_transform_1 z ^ 2)

private lemma modular_invariant_eq_ratio :
    complex_analytic_factor = fun z ↦ 1728 * analytic_auxiliary_function z ^ 3 / (analytic_auxiliary_function z ^ 3 - analytic_transform_1 z ^ 2) := rfl

private lemma has_deriv_at_modular_invariant {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt complex_analytic_factor (analytic_numerator z) z := by
  have h4 := derivative_analytic_auxiliary hz
  have abv_100 := derivative_analytic_transform hz
  have hF := analytic_discriminant_ne_zero (z := z)
  rw [modular_invariant_eq_ratio]
  refine (((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub (abv_100.pow 2)) hF).congr_deriv ?_
  simp only [analytic_numerator, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private lemma analytic_first_derivative {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt analytic_numerator (analytic_denominator z) z := by
  have h4 := derivative_analytic_auxiliary hz
  have abv_100 := derivative_analytic_transform hz
  have hF := analytic_discriminant_ne_zero (z := z)
  have e : analytic_numerator = fun x ↦
      (-1728 * (2 * Real.pi * I)) * analytic_auxiliary_function x ^ 2 * analytic_transform_1 x / (analytic_auxiliary_function x ^ 3 - analytic_transform_1 x ^ 2) := by
    funext x; simp only [analytic_numerator]
  rw [e]
  refine ((((h4.pow 2).const_mul (-1728 * (2 * Real.pi * I))).mul abv_100).div
    ((h4.pow 3).sub (abv_100.pow 2)) hF).congr_deriv ?_
  simp only [analytic_denominator, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma analytic_second_derivative {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt analytic_denominator (auxiliary_modular_function z) z := by
  have h2 := eisenstein_derivative_formula hz
  have h4 := derivative_analytic_auxiliary hz
  have abv_100 := derivative_analytic_transform hz
  have hF := analytic_discriminant_ne_zero (z := z)
  have e : analytic_denominator = fun x ↦
      (-288 * (2 * Real.pi * I) ^ 2) * analytic_auxiliary_function x *
        (analytic_transform x * analytic_auxiliary_function x * analytic_transform_1 x - 3 * analytic_auxiliary_function x ^ 3 - 4 * analytic_transform_1 x ^ 2) /
      (analytic_auxiliary_function x ^ 3 - analytic_transform_1 x ^ 2) := by
    funext x; simp only [analytic_denominator]
  rw [e]
  refine (((h4.const_mul (-288 * (2 * Real.pi * I) ^ 2)).mul
    ((((h2.mul h4).mul abv_100).sub ((h4.pow 3).const_mul 3)).sub ((abv_100.pow 2).const_mul 4))).div
    ((h4.pow 3).sub (abv_100.pow 2)) hF).congr_deriv ?_
  simp only [auxiliary_modular_function, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma deriv_modular_invariant_eventually {z : ℂ} (hz : 0 < z.im) :
    deriv complex_analytic_factor =ᶠ[𝓝 z] analytic_numerator :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
    (has_deriv_at_modular_invariant hw).deriv

private lemma second_deriv_modular_invariant_eventually {z : ℂ} (hz : 0 < z.im) :
    deriv (deriv complex_analytic_factor) =ᶠ[𝓝 z] analytic_denominator :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦ by
    rw [(deriv_modular_invariant_eventually hw).deriv_eq]
    exact (analytic_first_derivative hw).deriv

theorem analytic_at_complex_factor {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ complex_analytic_factor z := by
  have hd : DifferentiableOn ℂ complex_analytic_factor upperHalfPlaneSet := fun w hw ↦
    (has_deriv_at_modular_invariant hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem modular_invariant_differential_identity {z : ℂ} (hz : 0 < z.im) :
    (2 * deriv complex_analytic_factor z * deriv (deriv (deriv complex_analytic_factor)) z -
        3 * deriv (deriv complex_analytic_factor) z ^ 2) *
        (complex_analytic_factor z ^ 2 * (complex_analytic_factor z - 1728) ^ 2) +
      deriv complex_analytic_factor z ^ 4 *
        (complex_analytic_factor z ^ 2 - 1968 * complex_analytic_factor z + 2654208) = 0 := by
  rw [(second_deriv_modular_invariant_eventually hz).deriv_eq,
    (second_deriv_modular_invariant_eventually hz).eq_of_nhds,
    (deriv_modular_invariant_eventually hz).eq_of_nhds, (analytic_second_derivative hz).deriv]
  have hF := analytic_discriminant_ne_zero (z := z)
  simp only [modular_invariant_eq_ratio, analytic_numerator, analytic_denominator, auxiliary_modular_function]
  generalize analytic_transform z = X at hF ⊢
  generalize analytic_auxiliary_function z = Y at hF ⊢
  generalize analytic_transform_1 z = W at hF ⊢
  field_simp
  ring

end Corollaries_1
