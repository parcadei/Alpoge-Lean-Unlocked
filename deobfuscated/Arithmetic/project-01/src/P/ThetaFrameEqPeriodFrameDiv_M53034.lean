import P.PolynomialEliminationHypothesisHolds_M01339
import P.ArithmeticDegreeBound_M11249
import P.Core_M04962

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

private theorem theta_frame_eq_period_frame_div {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel_1 τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → Der_100 g M) :
    theta_frame_value M f (τ, z) = period_frame_value M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (the_102 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => the_102 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, period_frame_value, ← e, theta_frame_value]
  congr 1
  ext s t
  cases t with
  | none => simp [theta_value_derivative_vector, matrix_polynomial_eval]
  | some j =>
    have d := ((differentiable_theta_value h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, theta_value_derivative_vector, matrix_polynomial_eval, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem polynomial_elimination_of_local_conditions : arithmetic_measure_condition_2 := by
  intro g
  refine ⟨polynomial_dimension_bound g, ?_, fun M hM hd τ h L _ _ i y hy hζ => ((arithmetic_degree_bound_12 g M hM hd).1 τ h L i y hy hζ).1.ge⟩
  unfold polynomial_dimension_bound matrix_dimension_bound_1 differential_dimension_bound
  positivity

theorem polynomial_family_criterion_1 : polynomial_atlas_condition_10 := by
  intro g
  obtain ⟨N, hN, h⟩ := polynomial_elimination_hypothesis_holds g
  refine ⟨N, hN, fun M hM hd f => ?_⟩
  obtain ⟨q, hq, e⟩ := (h M hM hd).2.1 f
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  rw [← theta_frame_eq_period_frame_div hτ]
  convert e ((τ, z), s, t) hτ using 4
  ext r
  cases r <;> rfl

end NumberFieldEmbeddings_1
