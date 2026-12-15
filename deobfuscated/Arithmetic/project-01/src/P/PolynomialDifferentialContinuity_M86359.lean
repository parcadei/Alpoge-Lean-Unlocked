module
public import P.ComplexLatticeVector_M94780

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma theta_eq_period_polynomial (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) : theta_value_at_level M τ c = period_polynomial_value M 1 τ c := by
  unfold theta_value_at_level the_102 period_polynomial_value
  refine tsum_congr fun n => ?_
  simp [polynomial_theta_summand]
  rfl

private lemma period_polynomial_value_const_mul (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) :
    period_polynomial_value M (C a * Q) τ c = a * period_polynomial_value M Q τ c := by
  unfold period_polynomial_value
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [polynomial_theta_summand, eval_mul, eval_C, mul_assoc]

private lemma single_matrix_quadratic_sum (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma quadratic_poly_upper_triangular_basis (p : upper_triangular_indices g) :
    matrix_quadratic_poly (upper_triangular_basis_matrix p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [matrix_quadratic_poly, upper_triangular_basis_matrix, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, single_matrix_quadratic_sum, map_mul, map_ofNat]
  ring

theorem polynomial_differential_continuity : differentiable_family_condition_6 := by
  intro hreg g M τ c
  refine ⟨theta_eq_period_polynomial M τ c, fun hτ p => ?_⟩
  have h_loc_24996 : (fun t : ℂ => theta_value_at_level M (τ + t • upper_triangular_basis_matrix p) c) =
      fun t : ℂ => period_polynomial_value M 1 (τ + t • upper_triangular_basis_matrix p) c :=
    funext fun t => theta_eq_period_polynomial M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (upper_triangular_basis_matrix p)
  have eva_108 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold period_upper_entry
  rw [h_loc_24996, hd.deriv, one_mul, quadratic_poly_upper_triangular_basis, period_polynomial_value_const_mul,
    mul_div_cancel_left₀ _ eva_108]

end w_arith.AbelianHeights_1
