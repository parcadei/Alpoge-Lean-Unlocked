module
public import P.WittDenominatorNeZero_M49419

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace witt_denominator_ne_zero

theorem witt_eval_coeff_zero_1 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem eval_witt_denominator (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [witt_vector_mv_polynomial_eval, coe_eval₂Hom, witt_eval_coeff_zero_1, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, witt_eval_coeff_zero_1]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end witt_denominator_ne_zero

open witt_denominator_ne_zero in
theorem witt_denominator_nonzero : witt_denominator_ne_zero := by
  intro p _ K _ n α β den x hn hx h_loc_16210
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) h_loc_16210
  rw [sum_coordinate_data, map_pow, eval_witt_denominator p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
