module
public import P.WittDenominatorNeZero_M49419

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open MvPolynomial w_arith.V.is_adapted_family
open w_arith.V (eval_nested_mv_polynomial)

theorem polynomial_property_holds : eval_specialize_eq_map_nested_eval := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, eval_nested_mv_polynomial]
  | add p q hp hq => simp only [specialize, eval_nested_mv_polynomial, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, eval_nested_mv_polynomial, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
