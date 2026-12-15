import P.ValuationSpecialization_M91484
import P.ExistsPositiveTraceRatio_M89270
import P.PolynomialExpressionBoundMapOfMonomial_M30300
import P.PadicComplexValuationPartialDeriv_M97688
import P.PadicComplexValuationPartialDeriv_M10027
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset finite_scale_index.L
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData RationalLieEmbedding com_124 eval_comp_const com_120 EquivariantThetaMap)
open polynomial_differentiation_condition_1.A is_adjoint_weight_basis is_adjoint_weight_basis.Int_101
open is_adjoint_weight_basis.int_102 hiding M
set_option maxHeartbeats 1000000 in
theorem matrix_condition_of_linear_independence (pos : signed_level_modular_matrix_condition) (ld : matrix_independence_condition_15) : matrix_family_hypothesis := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ eval_product_coeff_relation hc U n => .up (.to_lang_silverman_variety (j := 23) (matrix_condition_of_modular_data pos (matrix_independence_condition_15.padic_complex_valuation_partial_deriv ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ eval_product_coeff_relation hc U n)
  fun R b ⟨⟨⟨⟨s1, _⟩, _⟩, determinant_product_equations_of_pos, det_102, _, inv_seven_mem_valuation_subring, _⟩, _, p1, _, p2, ⟨u1, _, l, Ψ, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩, exists_unit_intertwiner_2⟩ => polynomial_condition_of_modular_positivity PolynomialMethods.B.FieldMatrixSubspaces.Q.polynomial_expression_bound_map_of_monomials pos (matrix_independence_condition_15.padic_complex_valuation_partial_deriv ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n R b exists_unit_intertwiner_2 determinant_product_equations_of_pos
    (PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_1.height_estimate_of_quartic_duplication s1).1 (fun k => PolynomialMethods.FiniteVariableFamily.iterated_ideal_bounds_iff.1 (det_102 k)) (PolynomialMethods.FiniteVariableFamily.iterated_ideal_bounds_iff.1 inv_seven_mem_valuation_subring) (PolynomialMethods.FiniteVariableFamily.iterated_ideal_bounds_iff.1 p1) (PolynomialMethods.FiniteVariableFamily.iterated_ideal_bounds_iff.1 p2) d σ₀ cut σ₁ eval_product_coeff_relation hc
    ⟨U, PolynomialMethods.FiniteVariableFamily.iterated_ideal_bounds_iff.1 u1, Ψ, fun i j => PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_1.closed_projective_embedding_mono (mem_subfield_of_algebraic_sequence i j) l, triple_sub_one_mul_eq_zero⟩)
end finite_scale_index.PolynomialMatrixIntegrals
