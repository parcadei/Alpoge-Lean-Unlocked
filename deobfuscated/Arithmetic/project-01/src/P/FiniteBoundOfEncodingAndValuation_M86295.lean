import P.DifferentialHeightData_M94968
import P.PolynomialExpressionBoundMapOfMonomial_M73597

set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_bound_of_encoding_and_valuation : height_data_analytic_differential_condition → analytic_differential_condition_65 := by
  intro pl B _ _ _ A _ _ _ n O N θ θ' mv k s hs
  obtain ⟨o, -, -, -, -, -, x, y, -⟩ := (pl A n (N s)).2.2.1 (mv.transfer_invariant_valuation_predicate s hs)
  have e : ∀ T : A, Polynomial.aeval T (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (prime_ideal_extension_step n) j) = adjoint_sub_eq_smul_imaginary_unit n k T := fun T => map_sum _ _ _
  refine (root_pairing_trichotomy_2.map_pow_and_aeval_of_map_mul_right (N := N) ((root_pairing_trichotomy_2.polynomial_expression_bound_map_of_monomials (θ s) s).sub (root_pairing_trichotomy_2.dist_le_of_approximates_linear (θ' s) s)) ((mv.deriv s hs).congr_left fun t => ?_)
    (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (prime_ideal_extension_step n) j)).congr_left fun t => ?_
  · rw [root_pairing_trichotomy_2.wt (mv.wt s hs _).1 (mv.wt s hs _).2]
  · obtain ⟨x0, x1, -⟩ := x _ (mv.wt s hs (t - s)).1
    obtain ⟨frame_residual, mixed_anticommutator_eq_scaled_delta, -⟩ := y _ (mv.wt s hs (t - s)).2
    rw [e, e, root_pairing_trichotomy_2.hypersurface_bound_of_jacobian (fun j => thi_100 n j (N s)) _ _ o x0 x1 frame_residual mixed_anticommutator_eq_scaled_delta k (P := adjoint_sub_eq_smul_imaginary_unit n k (N s)) rfl]

end ProjectiveVarieties_1.centralizes_rational_vector
