import P.HeightEstimateOfQuarticDuplication_M79423
import P.ValuationParameterEstimate_M60026
import P.NormalizedWeightCoordinates_M63581

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
open PolynomialMethods.FiniteVariableFamily PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_1
theorem modular_divisibility_estimate [Sc] (pos : signed_level_modular_matrix_condition) (D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀) (d : polynomial_differentiation_condition_1.ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀) :
    PolynomialMethods.FiniteVariableFamily.determinant_product_equations (IntegralMatrixRealization ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀) (arithmetic_function_family_of_intertwining 8) Moc_103 fun η => η > 0 ∧ minpoly_estimate ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ η :=
  .up (.exi_138 (j := 9) (minimal_polynomial_of_modularity pos _ _ _ _ _ _ _ _ _ d) fun R b ⟨⟨⟨s1, _⟩, s2, mul_vec_eq_zero_of_det_ne_zero⟩, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators, inv_seven_mem_valuation_subring, _, h_loc_5823⟩ =>
    have g := valuation_parameter_estimate _ _ _ _ _ _ _ pos graded_fraction_generators_exist (PolynomialMethods.weighted_residue_bound.ArithmeticPlaces.weight_pairing_of_twisted_conjugacy graded_fraction_generators_exist) b (height_estimate_of_quartic_duplication s1) determinant_product_equations_of_pos (transport_matrix_bound.1 s2) (by
      rintro (⟨i, a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨i, a, b, _⟩ | ⟨i, a, b, _⟩)
      exacts [real_dependence_of_rational_bound (det_102 i a b), real_dependence_of_rational_bound (dominates_ackermann_of_graded_generators a b), real_dependence_of_rational_bound (inv_seven_mem_valuation_subring a b), real_dependence_of_rational_bound (mul_vec_eq_zero_of_det_ne_zero i a b), real_dependence_of_rational_bound (h_loc_5823 i a b)]) d
    ⟨_, ((congrArg abs (inv_inv _)).trans (Nat.abs_cast _)).le, inv_pos.2 (Nat.cast_pos.2 g.1), g.2⟩)
end finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
