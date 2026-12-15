import P.ExistsBoundedReductionOfLocalBounds_M42699

open Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

theorem analytic_differentiability_of_rank_conditions : bounded_reduction_derivative_condition → exists_spanning_family_with_det_norm_sq → matrix_product_norm_sq_bound_with_commutator → bounded_reduction_analytic_differentiability := by
  intro eigenvalue_valuation_eq_of_integral_left_mul gp eventually_one_le_weighted_norm_sq r p T U V N x ε du hN e0 e1 t1
  obtain ⟨-, symmetric_shear_conjugation, -, -, g1, -⟩ := gp _ p fun b => exi_110 (x b)
  have a := g1 fun a => exi_110 (V * N a * Uᴴ)
  have e : (of fun a b => ⟪exi_110 (V * N a * Uᴴ), exi_110 (x b)⟫_ℂ) = of fun a b => ⟪exi_110 (N a), exi_110 (Vᴴ * x b * U)⟫_ℂ := by
    ext a b
    rw [of_apply, of_apply, ((eigenvalue_valuation_eq_of_integral_left_mul r).2 _ _).1, ((eigenvalue_valuation_eq_of_integral_left_mul r).2 _ _).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have b : ∏ a, ‖exi_110 (V * N a * Uᴴ)‖ ^ 2 ≤ Real.exp (∑ a, (6 * ε + 2 * ‖exi_110 T‖ ^ 4 - ‖exi_110 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => le_trans ?_ (Real.add_one_le_exp _)
    have := eventually_one_le_weighted_norm_sq r T (N a) U V ε du (hN a).1 e0 e1 t1
    rw [(hN a).2] at this
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← neg_sub, Real.exp_neg] at b
  rw [← e, ← le_mul_inv_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left b symmetric_shear_conjugation)

end SmoothHypersurfaces_1.centralizes_rational_vector
