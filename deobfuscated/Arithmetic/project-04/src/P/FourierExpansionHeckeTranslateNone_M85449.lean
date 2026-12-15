module
public import P.ModularFunctionCondition_M46447

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane
open scoped Manifold

private lemma coe_hecke_translate_none {l : ℕ} (hl : 0 < l) (τ : ℍ) :
    (hecke_translate l none τ : ℂ) = (l : ℂ) * τ := by
  have has_fderiv_at_im_of_has_deriv_at : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  simp only [hecke_translate]
  rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]

private lemma mdiff_hecke_translate_none {l : ℕ} (hl : 0 < l) :
    MDiff (hecke_translate l none) := by
  intro τ
  have has_fderiv_at_im_of_has_deriv_at : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  have hmul : MDiff fun σ : ℍ => (l : ℂ) * σ := by
    rw [mdifferentiable_iff]
    exact (differentiable_id.const_mul (l : ℂ)).differentiableOn.congr fun z hz => by
      simp [ofComplex_apply_of_im_pos hz]
  exact (mdifferentiableAt_ofComplex has_fderiv_at_im_of_has_deriv_at).comp τ (hmul τ)

private lemma q_param_nat_mul (N l : ℕ) (z : ℂ) :
    Function.Periodic.qParam N ((l : ℂ) * z) = Function.Periodic.qParam N z ^ l := by
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem fourier_expansion_condition.fourier_expansion_hecke_translate_none {N A l : ℕ} (hl : 0 < l) {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : fourier_expansion_condition N A f β) :
    fourier_expansion_condition N (l * A) (fun τ => f (hecke_translate l none τ)) fun n =>
      if l ∣ n then β (n / l) else 0 := by
  refine ⟨fun τ => (h.1 _).comp τ (mdiff_hecke_translate_none hl τ), fun τ => ?_⟩
  have hs := h.2 (hecke_translate l none τ)
  rw [coe_hecke_translate_none hl, q_param_nat_mul] at hs
  have hinj : Function.Injective fun m : ℕ => l * m := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hl hab
  rw [← hinj.hasSum_iff]
  · rw [pow_mul]
    convert hs using 1
    funext m
    simp [Function.comp, Nat.mul_div_cancel_left m hl, pow_mul]
  · intro n hn
    have : ¬ l ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [this]

theorem modular_function_condition.fourier_expansion_hecke_translate_none {N l : ℕ} (hl : 0 < l) {I : AddSubgroup ℂ} {f : ℍ → ℂ}
    (h : modular_function_condition N I f) : modular_function_condition N I fun τ => f (hecke_translate l none τ) := by
  obtain ⟨A, β, hβ, hA⟩ := h
  refine ⟨l * A, _, fun n => ?_, hA.fourier_expansion_hecke_translate_none hl⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem

end Corollaries_1
