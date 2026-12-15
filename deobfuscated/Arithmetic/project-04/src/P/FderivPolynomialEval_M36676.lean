import P.WeightedFramePolynomials_M56032

noncomputable section

open MvPolynomial Filter Topology

namespace w_arith.Hyperbolic_1.PolynomialLinearIndependence

open w_arith.Hyperbolic_1

variable {n N : ℕ}

theorem fderiv_polynomial_eval_1 (G : MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    HasFDerivAt (fun z : Space_1 N => eval z G)
      (∑ i, eval y (pderiv i G) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : Space_1 N => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := hasFDerivAt_apply i y
    convert hp.mul hX using 1
    · ext z
      simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

theorem gradient_dot_fderiv_eq_zero (G : MvPolynomial (Fin N) ℂ) {χ : Space_1 n → Space_1 N}
    {y : Space_1 n} (hχ : DifferentiableAt ℂ χ y) (h0 : ∀ᶠ z in 𝓝 y, eval (χ z) G = 0)
    (v : Space_1 n) :
    prime_factors_at_chart G (χ y) ⬝ᵥ fderiv ℂ χ y v = 0 := by
  have hG := (fderiv_polynomial_eval_1 G (χ y)).comp y hχ.hasFDerivAt
  have h_loc_23187 : HasFDerivAt (fun z => eval (χ z) G) (0 : Space_1 n →L[ℂ] ℂ) y :=
    (hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h0
  have h1 := congrArg (fun L : Space_1 n →L[ℂ] ℂ => L v) (hG.unique h_loc_23187)
  simpa [prime_factors_at_chart, dotProduct] using h1

theorem gradient_dot_eq_degree_mul_eval {G : MvPolynomial (Fin N) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (y : Space_1 N) :
    prime_factors_at_chart G y ⬝ᵥ y = e * eval y G := by
  have h := congrArg (eval y) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [prime_factors_at_chart, dotProduct]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem differentiable_at_nested_eval_div (Z : SeparatingFormFamily n) (S : Polynomial (MvPolynomial (Fin n) ℂ))
    {U : Set (Space_1 n)} {τ : Space_1 n → ℂ} (hU : Z.evaluation_chart_condition U τ) {y : Space_1 n} (hy : y ∈ U) :
    DifferentiableAt ℂ (fun z => eval_nested_mv_polynomial S (z, τ z) / eval z Z.scaled_ball_mean_le_integral) y := by
  have hτ : DifferentiableAt ℂ τ y := hU.2.1.differentiableAt (hU.1.mem_nhds hy)
  have hd : eval y Z.scaled_ball_mean_le_integral ≠ 0 := (hU.2.2 y hy).2
  have exi_115 : ∀ P : MvPolynomial (Fin n) ℂ, DifferentiableAt ℂ (fun z : Space_1 n => eval z P) y :=
    fun P => (fderiv_polynomial_eval_1 P y).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z => eval_nested_mv_polynomial S (z, τ z)) y := by
    simp only [eval_nested_mv_polynomial, Polynomial.eval₂_eq_sum_range]
    exact DifferentiableAt.fun_sum fun k _ => (exi_115 _).mul (hτ.pow k)
  simp only [div_eq_mul_inv]
  exact hnum.fun_mul ((exi_115 Z.scaled_ball_mean_le_integral).fun_inv hd)

theorem fderiv_apply_coordinate_2 {χ : Space_1 n → Space_1 N} {y : Space_1 n}
    (h : ∀ i, DifferentiableAt ℂ (fun z => χ z i) y) (v : Space_1 n) (i : Fin N) :
    fderiv ℂ χ y v i = fderiv ℂ (fun z => χ z i) y v := by
  change fderiv ℂ (fun z i => χ z i) y v i = _
  rw [fderiv_pi h]
  rfl

end w_arith.Hyperbolic_1.PolynomialLinearIndependence
