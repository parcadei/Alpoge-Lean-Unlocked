module
public import P.ModularFunctionCondition_M46447

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane
open scoped MatrixGroups

private theorem coeffs_eq_zero_of_linear_vanish {c d : ℤ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
  have hc : c = 0 := by
    rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_ne_zero
  subst hc
  refine ⟨rfl, ?_⟩
  simpa using h

private theorem modular_denominator_ne_zero_1 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := coeffs_eq_zero_of_linear_vanish h
  have dif_105 := g.2
  rw [Matrix.det_fin_two] at dif_105
  simp [h0, h1] at dif_105

private theorem hecke_bottom_row (l : ℕ) (hl : 0 < l) (B : Option (Fin l)) :
    hecke_representative l B 1 0 = 0 ∧ hecke_representative l B 1 1 ≠ 0 := by
  cases B <;> simp [hecke_representative, hl.ne']

private theorem hecke_action_eq {l : ℕ} (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    ((hecke_translate l B τ : ℍ) : ℂ) =
      (((hecke_representative l B 0 0 : ℤ) : ℂ) * τ + ((hecke_representative l B 0 1 : ℤ) : ℂ)) /
        (((hecke_representative l B 1 0 : ℤ) : ℂ) * τ + ((hecke_representative l B 1 1 : ℤ) : ℂ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases B with
  | none =>
    have has_fderiv_at_im_of_has_deriv_at : 0 < ((l : ℂ) * τ).im := by
      simpa using mul_pos hl' τ.im_pos
    simp only [hecke_translate, hecke_representative]
    rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]
    simp
  | some k =>
    have has_fderiv_at_im_of_has_deriv_at : 0 < (((τ : ℂ) + k.val) / l).im := by
      simpa using div_pos τ.im_pos hl'
    simp only [hecke_translate, hecke_representative]
    rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]
    simp

private theorem fractional_linear_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ)
    (hN : ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) ≠ 0) :
    (((M 0 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 0 1 : ℤ) : ℂ)) /
      (((M 1 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 1 1 : ℤ) : ℂ)) =
    ((((M * N) 0 0 : ℤ) : ℂ) * z + (((M * N) 0 1 : ℤ) : ℂ)) /
      ((((M * N) 1 0 : ℤ) : ℂ) * z + (((M * N) 1 1 : ℤ) : ℂ)) := by
  set D := ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) with hD
  have e : ∀ i : Fin 2, ((M i 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) / D) +
      ((M i 1 : ℤ) : ℂ) = ((((M * N) i 0 : ℤ) : ℂ) * z + (((M * N) i 1 : ℤ) : ℂ)) / D := by
    intro i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [e 0, e 1, div_div_div_cancel_right₀ hN]

theorem hecke_translate_smul {l : ℕ} (hl : 0 < l) {B B' : Option (Fin l)} {g γ : SL(2, ℤ)}
    (h : hecke_representative l B * g.1 = γ.1 * hecke_representative l B') (τ : ℍ) :
    hecke_translate l B (g • τ) = γ • hecke_translate l B' τ := by
  have hB' : ((hecke_representative l B' 1 0 : ℤ) : ℂ) * τ + ((hecke_representative l B' 1 1 : ℤ) : ℂ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := hecke_bottom_row l hl B'
    simpa [h0] using h1
  apply UpperHalfPlane.ext
  rw [hecke_action_eq hl, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    hecke_action_eq hl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [fractional_linear_mul _ _ _ (modular_denominator_ne_zero_1 g τ), fractional_linear_mul _ _ _ hB', h]

end Corollaries_1
