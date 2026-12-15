module
public import P.RealBoundOfPrimeEstimates_M25128

@[expose] public section

namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_degree_estimate_17 : witt_lift_eval_substitution := by
  intro p _ n r F x y A
  rw [padic_polynomial_substitution_1, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, integer_witt_lift]
  have h : bivariate_coefficient_vector r F x y (binary_variable_index (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, wed_100⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff v.1.2) h

end w_arith.Roth_1
