import P.ExistsAlgClosedValuationExtension_M66040

section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm

def bivariate_specialization {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def witt_linear_factorization_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (eval_bivariate G 0 1) →
    ∀ (h_loc_24364 : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (u w : Polynomial (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
        IsUnit h_loc_24364 →
      u * bivariate_specialization G + w * Polynomial.derivative (bivariate_specialization G) = Polynomial.C h_loc_24364 →
      ∃ θ : Fin q → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (eval_bivariate G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end w_arith.ridout_form_condition
