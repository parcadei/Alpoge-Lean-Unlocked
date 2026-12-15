module
public import P.ModularDiscriminantSmul_M92674
public import P.HasDerivAtModularJ_M27299

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem has_deriv_at_modular_action (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + g 1 1 ≠ 0) :
    HasDerivAt (fun w : ℂ => ((g 0 0 : ℂ) * w + g 0 1) / ((g 1 0 : ℂ) * w + g 1 1))
      (1 / ((g 1 0 : ℂ) * z + g 1 1) ^ 2) z := by
  have dif_105 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have h := (((hasDerivAt_id' z).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)).div
    (((hasDerivAt_id' z).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)) hz
  convert h using 1
  rw [mul_one, mul_one]
  nth_rewrite 1 [← dif_105]
  ring

private theorem eq_sign_of_fix_generic_point {τ : ℍ} (h₀ : modular_discriminant τ ≠ 0) (h₁ : modular_discriminant τ ≠ 1728)
    {g : SL(2, ℤ)} (hg : g • τ = τ) : g = 1 ∨ g = -1 := by
  have hcoe : ∀ z : ℍ,
      ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
    intro z
    rw [coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hden : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    have h := denom_ne_zero (g : GL (Fin 2) ℝ) τ
    rwa [ModularGroup.denom_apply] at h
  have hfix : ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) = τ := by
    rw [← hcoe, hg]
  have exi_115 : (fun z : ℂ => modular_discriminant (ofComplex z)) =ᶠ[𝓝 (τ : ℂ)]
      (fun z : ℂ => modular_discriminant (ofComplex z)) ∘
        (fun w : ℂ => ((g 0 0 : ℂ) * w + g 0 1) / ((g 1 0 : ℂ) * w + g 1 1)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos] with z hz
    simp only [Function.comp_apply]
    rw [show ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) = ((g • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ)
      from (hcoe ⟨z, hz⟩).symm, ofComplex_apply, modular_discriminant_smul, ofComplex_apply_of_im_pos hz]
  have hcomp :=
    HasDerivAt.comp_of_eq (τ : ℂ) (has_deriv_at_modular_j τ) (has_deriv_at_modular_action g hden) hfix.symm
  have huniq := (has_deriv_at_modular_j τ).unique (hcomp.congr_of_eventuallyEq exi_115)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have h_ne_zero_608 : ModularForm.E₄ τ ≠ 0 := by
    intro h
    apply h₀
    rw [modular_discriminant, h]
    simp
  have h_ne_zero_670 : ModularForm.E₆ τ ≠ 0 := by
    intro h
    apply h₁
    have h' := j_sub_exceptional_value τ
    rw [h, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h'
    exact h'
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hF : -(2 * π * Complex.I) * ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ /
      ModularForm.discriminant τ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hπ) (pow_ne_zero 2 h_ne_zero_608)) h_ne_zero_670) hΔ
  have hm : 1 / ((g 1 0 : ℂ) * τ + g 1 1) ^ 2 = 1 :=
    mul_left_cancel₀ hF (huniq.symm.trans (mul_one _).symm)
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hden), eq_comm, sq, mul_self_eq_one_iff] at hm
  have hc : g 1 0 = 0 := by
    have has_fderiv_at_im_of_has_deriv_at : ((g 1 0 : ℂ) * τ + g 1 1).im = 0 := by
      rcases hm with h | h <;> rw [h] <;> simp
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, UpperHalfPlane.coe_im] at has_fderiv_at_im_of_has_deriv_at
    exact_mod_cast (mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at).resolve_right τ.im_pos.ne'
  rw [hc, Int.cast_zero, zero_mul, zero_add] at hm hfix
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 := by
    rcases hm with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have has_matrix_derivative_at_ratio : (g 1 1 : ℂ) ≠ 0 := by rcases hd with h | h <;> simp [h]
  rw [div_eq_iff has_matrix_derivative_at_ratio] at hfix
  have ha : g 0 0 = g 1 1 := by
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hfix
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, mul_zero, UpperHalfPlane.coe_im] at has_fderiv_at_im_of_has_deriv_at
    rw [zero_add, mul_comm τ.im] at has_fderiv_at_im_of_has_deriv_at
    exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' has_fderiv_at_im_of_has_deriv_at
  have hb : g 0 1 = 0 := by
    rw [ha, mul_comm (τ : ℂ), add_eq_left] at hfix
    exact_mod_cast hfix
  rcases hd with hd | hd
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem card_stabilizer_generic {τ : ℍ} (h₀ : modular_discriminant τ ≠ 0) (h₁ : modular_discriminant τ ≠ 1728) :
    Nat.card {g : SL(2, ℤ) // g • τ = τ} = 2 := by
  have eva_108 : (1 : SL(2, ℤ)) ≠ -1 := by
    intro h
    have h' := congrArg (fun g : SL(2, ℤ) => g 0 0) h
    simp at h'
  have hiff : ∀ g : SL(2, ℤ), g • τ = τ ↔ g ∈ ({1, -1} : Finset SL(2, ℤ)) := by
    intro g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact eq_sign_of_fix_generic_point h₀ h₁
    · rintro (rfl | rfl)
      · exact one_smul _ _
      · rw [ModularGroup.SL_neg_smul, one_smul]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_pair eva_108]

end Corollaries_1
