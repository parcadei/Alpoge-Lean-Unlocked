module
public import P.WeightedPolynomialHom_M51505

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open MvPolynomial UpperHalfPlane

namespace specialization_of_weighted_eisenstein

theorem eval_weighted_homogeneous_scale_1 {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsWeightedHomogeneous ![4, 6] d)
    (a : Fin 2 → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (![4, 6] : Fin 2 → ℕ) i * a i) P = μ ^ d * eval a P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, (![4, 6] : Fin 2 → ℕ) i * m i = d := by
    rw [← hP (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem evaluate_eisenstein_pair (P : MvPolynomial (Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval ![weighted_polynomial_hom 4 ModularForm.E₄, weighted_polynomial_hom 6 ModularForm.E₆] P x =
      eval (fun i => (![weighted_polynomial_hom 4 ModularForm.E₄, weighted_polynomial_hom 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) P := by
  change Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) x (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

theorem modular_form_as_eisenstein_polynomial {w : ℕ} {f : ℍ → ℂ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : P.IsWeightedHomogeneous ![4, 6] w)
    (hf : ∀ τ, f τ = eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P) :
    weighted_polynomial_hom w f = aeval ![weighted_polynomial_hom 4 ModularForm.E₄, weighted_polynomial_hom 6 ModularForm.E₆] P := by
  funext x
  have wed_100 : (fun i => (![weighted_polynomial_hom 4 ModularForm.E₄, weighted_polynomial_hom 6 ModularForm.E₆] : Fin 2 → ℍ × ℂ → ℂ) i x) =
      fun i => x.2 ^ (![4, 6] : Fin 2 → ℕ) i * ![ModularForm.E₄ x.1, ModularForm.E₆ x.1] i := by
    funext i
    fin_cases i <;> rfl
  rw [evaluate_eisenstein_pair, wed_100, eval_weighted_homogeneous_scale_1 hP, weighted_polynomial_hom, hf]

end specialization_of_weighted_eisenstein

open specialization_of_weighted_eisenstein in
theorem polynomial_substitution_criterion : specialization_of_weighted_eisenstein := by
  intro hLP h_le_1228 N ι _ k g hN F hF hinv
  obtain ⟨W, f, hFf⟩ := h_le_1228 N ι k g hN F hF hinv
  have h_lt_1145 : F = ∑ w ∈ Finset.range (W + 1), weighted_polynomial_hom w (f w) := by
    funext x
    rw [hFf x, Finset.sum_apply]
    rfl
  rw [h_lt_1145, ← Matrix.range_cons_cons_empty (weighted_polynomial_hom 4 ModularForm.E₄) (weighted_polynomial_hom 6 ModularForm.E₆) ![],
    Algebra.adjoin_range_eq_range_aeval]
  refine Subalgebra.sum_mem _ fun w _ => ?_
  obtain ⟨P, hP, hPf⟩ := hLP w (f w)
  exact ⟨P, (modular_form_as_eisenstein_polynomial hP hPf).symm⟩

end w_arith.Variants_1.is_surjective_mod_prime
