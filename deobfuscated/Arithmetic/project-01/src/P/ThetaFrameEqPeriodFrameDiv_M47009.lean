import P.PolynomialEliminationHypothesisHolds_M01339
import P.MultivariatePolynomialCondition_M84517
import P.MatrixDifferentialProperty_M07088

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

private theorem deriv_coordinate_eq_fderiv {g : ℕ} {f : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (j : Fin g) :
    deriv (fun t : ℂ => f (z + Pi.single j t)) 0 = fderiv ℂ f z (Pi.single j 1) := by
  have h_loc_17868 : (fun t : ℂ => z + Pi.single j t) = fun t => z + t • (Pi.single j 1 : Fin g → ℂ) := by
    funext t
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hd : HasDerivAt (fun t : ℂ => z + Pi.single j t) (Pi.single j 1) 0 := by
    rw [h_loc_17868]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin g → ℂ)).const_add z
  have hz : z + Pi.single j (0 : ℂ) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + Pi.single j (0 : ℂ)) := by
    rw [hz]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hd).deriv

private theorem theta_frame_eq_period_frame_div {g M : ℕ} (I : Option (Fin g) → Der_100 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) (hτ : Siegel_1 τ) :
    NumberFieldEmbeddings_1.theta_frame_value M I (τ, z) =
      period_frame_value M τ z I / (2 * Real.pi * Complex.I) ^ g := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have h_loc_21243 : (of fun s t : Option (Fin g) =>
      NumberFieldEmbeddings_1.theta_value_derivative_vector M (τ, z) (.inr (I s)) (.inl (t.elim (.inl true) .inr))) =
      (of fun s t : Option (Fin g) => t.elim (the_102 M τ z (I s)) fun j =>
        fderiv ℂ (fun w => the_102 M τ w (I s)) z (Pi.single j 1)) *
        diagonal (fun t : Option (Fin g) => t.elim 1 fun _ => c⁻¹) := by
    ext s t
    rw [mul_diagonal]
    cases t with
    | none => simp [NumberFieldEmbeddings_1.theta_value_derivative_vector, NumberFieldEmbeddings_1.matrix_polynomial_eval]
    | some j =>
      have hdiff := matrix_differential_property g M τ (I s) hτ z
      simp only [of_apply, Option.elim_some]
      rw [NumberFieldEmbeddings_1.theta_value_derivative_vector]
      simp only [NumberFieldEmbeddings_1.matrix_polynomial_eval, Sum.elim_inr]
      rw [deriv_coordinate_eq_fderiv hdiff j, div_eq_mul_inv]
  unfold NumberFieldEmbeddings_1.theta_frame_value period_frame_value
  rw [h_loc_21243, det_mul, det_diagonal, Fintype.prod_option]
  simp [Finset.prod_const, div_eq_mul_inv]

theorem polynomial_map_estimate : polynomial_atlas_condition_10 := by
  intro g
  obtain ⟨N, hN, h⟩ := NumberFieldEmbeddings_1.polynomial_elimination_hypothesis_holds g
  refine ⟨N, hN, fun M hM hd I => ?_⟩
  obtain ⟨q, hq, hrel⟩ := (h M hM hd).2.1 I
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  have hx : (fun r : NumberFieldEmbeddings_1.theta_coordinate_index g M =>
      ((if r.isRight then t else s : ℂˣ) : ℂ) * NumberFieldEmbeddings_1.matrix_polynomial_eval M (τ, z) r) =
      Sum.elim (fun c => (s : ℂ) * theta_value_at_level M τ c)
        (fun c => (t : ℂ) * the_102 M τ z c) := by
    funext r
    cases r <;> simp [NumberFieldEmbeddings_1.matrix_polynomial_eval]
  have key := hrel ((τ, z), s, t) hτ
  simp only at key
  rw [hx, theta_frame_eq_period_frame_div I z hτ] at key
  exact key

end w_arith.AbelianHeights_1
