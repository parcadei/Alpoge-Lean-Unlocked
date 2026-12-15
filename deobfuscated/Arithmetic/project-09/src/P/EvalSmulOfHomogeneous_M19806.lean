import P.SumPullbackEqOfBilinearFormEq_M29184

noncomputable section

open Filter Topology

namespace w_arith.Hyperbolic_1.AnalyticMaps

variable {N : ℕ}

private theorem has_fderiv_at_eval (p : MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    HasStrictFDerivAt (fun z : Space_1 N => MvPolynomial.eval z p)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i p) •
        (ContinuousLinearMap.proj i : Space_1 N →L[ℂ] ℂ)) y := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasStrictFDerivAt_const (𝕜 := ℂ) a y
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun z : Space_1 N => z i) (ContinuousLinearMap.proj i : Space_1 N →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj i : Space_1 N →L[ℂ] ℂ).hasStrictFDerivAt
    convert hp.mul hX using 1
    · funext z; simp
    · ext v
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

theorem exists_strict_fderiv_eval_dot_product (p : MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    ∃ L : Space_1 N →L[ℂ] ℂ, HasStrictFDerivAt (fun z : Space_1 N => MvPolynomial.eval z p) L y ∧
      ∀ v, L v = prime_factors_at_chart p y ⬝ᵥ v := by
  refine ⟨_, has_fderiv_at_eval p y, fun v => ?_⟩
  simp [prime_factors_at_chart, dotProduct]

theorem analytic_at_mv_polynomial_eval_1 (p : MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    AnalyticAt ℂ (fun z : Space_1 N => MvPolynomial.eval z p) y :=
  AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space_1 N)) p y (Set.mem_univ y)

theorem eval_smul_of_homogeneous {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : Space_1 N) :
    MvPolynomial.eval (c • y) p = c ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have exists_weighted_homogeneous_monic_relation := hp (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, s i = d := by
    rw [← exists_weighted_homogeneous_monic_relation]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring

theorem gradient_smul_of_homogeneous {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : Space_1 N) :
    prime_factors_at_chart p (c • y) = c ^ (d - 1) • prime_factors_at_chart p y := by
  funext i
  simp only [prime_factors_at_chart, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_homogeneous hp.pderiv c y

theorem gradient_dot_eq_degree_mul_eval {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (y : Space_1 N) :
    prime_factors_at_chart p y ⬝ᵥ y = d * MvPolynomial.eval y p := by
  have h := congrArg (MvPolynomial.eval y) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h
  rw [← h]
  simp [prime_factors_at_chart, dotProduct, mul_comm]

end w_arith.Hyperbolic_1.AnalyticMaps
