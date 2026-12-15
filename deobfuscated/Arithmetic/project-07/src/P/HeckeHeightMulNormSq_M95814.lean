module

public import P.ExistsMaximalImaginaryTranslate_M74935
public import P.MemHeckeRepresentativesIff_M82155

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

theorem hecke_height_mul_norm_sq {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m)
    (τ : ℍ) : ∃ c e : ℤ, (c, e) ≠ 0 ∧
      modular_height_1 (hecke_action x τ) * ‖(c : ℂ) * (x.1 * τ + x.2.1) + e * x.2.2‖ ^ 2 = m * τ.im := by
  obtain ⟨γ, hγ⟩ := exists_maximal_imaginary_translate (hecke_action x τ)
  obtain ⟨eventually_det_norm_controls_sum, hm, -⟩ := mem_hecke_representatives_iff.mp hx
  have has_matrix_derivative_at_ratio : x.2.2 ≠ 0 := by
    rintro h
    exact hm (by rw [← eventually_det_norm_controls_sum, h, mul_zero])
  have hd : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast has_matrix_derivative_at_ratio
  have hτ' := coe_hecke_action hx τ
  set w : ℂ := ((γ 1 0 : ℤ) : ℂ) * (x.1 * τ + x.2.1) + ((γ 1 1 : ℤ) : ℂ) * x.2.2 with hw
  have hden : denom γ (hecke_action x τ) = w / x.2.2 := by
    rw [ModularGroup.denom_apply, hτ', hw]
    field_simp
  have has_fderiv_at_im_of_has_deriv_at : (hecke_action x τ).im = x.1 * τ.im / x.2.2 := by
    rw [← UpperHalfPlane.coe_im, hτ']
    simp [Complex.div_natCast_im]
  refine ⟨γ 1 0, γ 1 1, ?_, ?_⟩
  · intro h
    have dif_105 := γ.det_coe
    rw [Matrix.det_fin_two] at dif_105
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at dif_105
    simp at dif_105
  · have hw0 : w ≠ 0 := by
      intro h0
      apply UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) (hecke_action x τ)
      rw [show denom (γ : GL (Fin 2) ℝ) (hecke_action x τ) = denom γ (hecke_action x τ) from rfl,
        hden, h0, zero_div]
    rw [← hγ, ModularGroup.im_smul_eq_div_normSq, hden, has_fderiv_at_im_of_has_deriv_at, Complex.normSq_div,
      Complex.normSq_natCast, ← Complex.sq_norm, ← eventually_det_norm_controls_sum]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hd' : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast has_matrix_derivative_at_ratio
    push_cast
    field_simp
    rfl

end PolynomialMinor
