module
public import P.PolynomialDependencyCondition_M08075

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

private theorem eval_smul_of_homogeneous_ternary {σ F : Type} [Field F] {n : ℕ} {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous n) (a : F) (x : σ → F) : eval (a • x) p = a ^ n * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

theorem finite_coordinate_polynomial_condition : polynomial_atlas_condition_11 := by
  intro F _ δ f a x
  funext e
  simp only [HomogeneousBinaryMap.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_homogeneous_ternary (f.homogeneous e) a x

end w_arith.uniform_boundedness_of_preperiodic_points
