import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Topology

namespace w_arith.Hyperbolic_1.DifferentialIntegration.differential_measure_of_analytic_matrix.AnalyticEvaluation_1

variable {n : ℕ}

theorem analytic_at_mv_polynomial_eval_1 (f : MvPolynomial (Fin n) ℂ) (ξ : Space_1 n) :
    AnalyticAt ℂ (fun ξ : Space_1 n => MvPolynomial.eval ξ f) ξ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun ξ : Space_1 n => ξ i) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt ξ
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul hi

theorem analytic_at_nested_eval_1 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space_1 n × ℂ) :
    AnalyticAt ℂ (eval_nested_mv_polynomial S) p := by
  have h : eval_nested_mv_polynomial S = fun p : Space_1 n × ℂ =>
      ∑ i ∈ Finset.range (S.natDegree + 1), MvPolynomial.eval p.1 (S.coeff i) * p.2 ^ i := by
    funext p
    simp [eval_nested_mv_polynomial, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((analytic_at_mv_polynomial_eval_1 (S.coeff i) p.1).comp analyticAt_fst).mul (analyticAt_snd.pow i)

private def split_last_coordinate : Space_1 (n + 1) →L[ℂ] Space_1 n × ℂ :=
  (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).prod
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0)

private theorem split_tail_head (q : Space_1 (n + 1)) : split_last_coordinate q = (Fin.tail q, q 0) := rfl

theorem analytic_at_eval_tail (f : MvPolynomial (Fin n) ℂ) (q : Space_1 (n + 1)) :
    AnalyticAt ℂ (fun q : Space_1 (n + 1) => MvPolynomial.eval (Fin.tail q) f) q := by
  have ht : AnalyticAt ℂ (fun q : Space_1 (n + 1) => Fin.tail q) q :=
    (ContinuousLinearMap.pi fun i : Fin n =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).analyticAt q
  exact (analytic_at_mv_polynomial_eval_1 f (Fin.tail q)).comp ht

theorem analytic_at_nested_eval_tail (S : Polynomial (MvPolynomial (Fin n) ℂ)) (q : Space_1 (n + 1)) :
    AnalyticAt ℂ (fun q : Space_1 (n + 1) => eval_nested_mv_polynomial S (Fin.tail q, q 0)) q := by
  have h := (analytic_at_nested_eval_1 S (split_last_coordinate q)).comp (split_last_coordinate.analyticAt q)
  simpa [Function.comp_def, split_tail_head] using h

theorem cont_diff_at_nested_eval (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space_1 n × ℂ) :
    ContDiffAt ℂ 1 (eval_nested_mv_polynomial S) p :=
  (analytic_at_nested_eval_1 S p).contDiffAt

theorem exists_nonzero_vertical_derivative (Z : SeparatingFormFamily n) {ξ : Space_1 n} {t : ℂ} (hΔ : MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0)
    (ht : eval_nested_mv_polynomial Z.eqn (ξ, t) = 0) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun s => eval_nested_mv_polynomial Z.eqn (ξ, s)) c t := by
  set p := Z.eqn.map (MvPolynomial.eval ξ) with hp
  have he : ∀ s, eval_nested_mv_polynomial Z.eqn (ξ, s) = p.eval s := fun s => by simp [eval_nested_mv_polynomial, hp, Polynomial.eval_map]
  refine ⟨p.derivative.eval t, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Z.exists_integer_of_power_basis_exists_root
    intro h0
    have h1 := congrArg (fun r => Polynomial.eval₂ (MvPolynomial.eval ξ) t r) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have h2 : Polynomial.eval₂ (MvPolynomial.eval ξ) t Z.eqn = 0 := ht
    have h3 : Polynomial.eval₂ (MvPolynomial.eval ξ) t (Polynomial.derivative Z.eqn) = p.derivative.eval t := by
      rw [hp, Polynomial.derivative_map, Polynomial.eval_map]
    rw [h2, h3, h0] at h1
    exact hΔ (by simpa using h1.symm)
  · have : (fun s => eval_nested_mv_polynomial Z.eqn (ξ, s)) = fun s => p.eval s := funext he
    rw [this]
    exact p.hasDerivAt t

end w_arith.Hyperbolic_1.DifferentialIntegration.differential_measure_of_analytic_matrix.AnalyticEvaluation_1
