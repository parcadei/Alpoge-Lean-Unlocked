import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.DifferentialIntegration.analytic_derivative_bound_condition.PolynomialMatrixDerivative

open MvPolynomial

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def complement_jacobian (P : ι → MvPolynomial (Fin N) ℂ) (y : Space_1 N) : Matrix ι (Fin N) ℂ :=
  Matrix.of fun m i => eval y (pderiv i (P m))

theorem continuous_mv_polynomial_eval (p : MvPolynomial (Fin N) ℂ) : Continuous fun y : Space_1 N => eval y p :=
  MvPolynomial.continuous_eval p

omit [Fintype ι] in
theorem continuous_complement_jacobian (P : ι → MvPolynomial (Fin N) ℂ) : Continuous (complement_jacobian P) :=
  continuous_pi fun m => continuous_pi fun i => continuous_mv_polynomial_eval (pderiv i (P m))

theorem has_deriv_at_polynomial_eval (p : MvPolynomial (Fin N) ℂ) {X : ℂ → Space_1 N} {V : Space_1 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s => eval (X s) p) (prime_factors_at_chart p (X t) ⬝ᵥ V) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : prime_factors_at_chart (C a) (X t) ⬝ᵥ V = 0 := by
      unfold prime_factors_at_chart
      simp [dotProduct]
    simp only [eval_C, e]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp [prime_factors_at_chart, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => X s j) (V j) t := hasDerivAt_pi.1 h j
    simp only [map_mul, eval_X]
    convert hp.mul hj using 1
    simp only [prime_factors_at_chart, dotProduct, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    simp [apply_ite (eval (X t)), mul_comm, mul_left_comm]

omit [Fintype ι] in
theorem polynomial_family_derivative_jacobian (P : ι → MvPolynomial (Fin N) ℂ) {X : ℂ → Space_1 N} {V : Space_1 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s m => eval (X s) (P m)) (complement_jacobian P (X t) *ᵥ V) t :=
  hasDerivAt_pi.2 fun m => has_deriv_at_polynomial_eval (P m) h

theorem analytic_at_polynomial_family_eval (P : κ → ι → MvPolynomial (Fin N) ℂ) {X : ℂ → Space_1 N} {z : ℂ}
    (h : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun s a m => eval (X s) (P a m)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_analyticAt] with s hs
  exact (hasDerivAt_pi.2 fun a => polynomial_family_derivative_jacobian (P a) hs.differentiableAt.hasDerivAt).differentiableAt

end w_arith.Hyperbolic_1.DifferentialIntegration.analytic_derivative_bound_condition.PolynomialMatrixDerivative
