module
public import P.TopDifferentialForm_M06618

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

theorem eval_top_differential_form : number_field_height_condition_13 := by
  intro g a b
  simp only [w_arith.ridout_form_condition.eval_bivariate, top_differential_form, Corollaries_1.differential_exactness, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  rfl

end w_arith.FinitePolynomialEstimates
