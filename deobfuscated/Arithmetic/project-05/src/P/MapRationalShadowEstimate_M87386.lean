module
public import P.PoleBoundData_M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm

namespace witt_vector_evaluation_identity

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)

theorem map_padic_coordinate_eval (G : MvPolynomial (Fin 2) R) :
    map f (padic_coordinate_eval R r G) = padic_coordinate_eval S r (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [padic_coordinate_eval]
  | add P Q hP hQ => simp only [padic_coordinate_eval, map_add] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P n hP =>
    simp only [padic_coordinate_eval, map_mul, map_X] at hP ⊢
    rw [hP]
    fin_cases n <;> simp

theorem map_auxiliary_polynomial : map f (seven_index_polynomial_1 R r) = seven_index_polynomial_1 S r := by
  simp [seven_index_polynomial_1, map_prod]

theorem map_seven_index_polynomial : map f (seven_index_polynomial R r) = seven_index_polynomial S r := by
  simp [seven_index_polynomial, map_prod]

theorem map_rational_shadow_estimate (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (j : Fin 5) :
    map f (rational_shadow_estimate R r K' G s₀ n₀ M j) = rational_shadow_estimate S r K' (map f G) (f s₀) (f n₀) (f M) j := by
  fin_cases j <;>
    simp [rational_shadow_estimate, map_padic_coordinate_eval, map_auxiliary_polynomial, map_seven_index_polynomial]

end witt_vector_evaluation_identity

theorem witt_vector_evaluation_formula : witt_vector_evaluation_identity := by
  intro F _ _ p _ K _ d q r m K' σ G s₀ n₀ M L complex_function_pairing hconst
  funext x
  rw [witt_coordinate_lift, BlowupSequenceOpenCover.witt_constraint_polynomials, ← MvPolynomial.eval₂_map, witt_vector_evaluation_identity.map_rational_shadow_estimate, complex_function_pairing, hconst]
  simp

end w_arith.ridout_form_condition
