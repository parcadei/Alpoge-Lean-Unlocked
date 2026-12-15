module
public import P.BivariateLift_M08967

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

theorem number_field_extension_property_20 : effective_number_field_condition := by
  intro F _ _ g a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  simp only [w_arith.ridout_form_condition.eval_bivariate, bivariate_lift, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have ten_101 : (b : F) ^ (g.natDegree + 1) = b * b ^ (g.natDegree - i) * b ^ i := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [Algebra.smul_def, div_pow, ten_101]
  field_simp

end w_arith.FinitePolynomialEstimates
