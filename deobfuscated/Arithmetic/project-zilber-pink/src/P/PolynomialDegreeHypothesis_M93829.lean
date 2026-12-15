import P.ExistsLocalAnalyticTest_M73067
import P.ExistsBoundedAnnihilatorOfAeval_M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix Complex MvPolynomial
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition TaggedMatrixPreservation BoundedAlgebraicInteger bounded_complex_family)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds com_124)
open E (Equ_100 conjugate_orbit_condition ComplexVectorPairData measure_continuity_condition_5)
open fib_100 (finite_index_span_condition)
variable (S : DerivationEmbeddingInvariance)
def polynomial_degree_hypothesis_5 : Prop := ∀ D, has_valuation_pullback_bounds D → PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds D) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ y U (B M : ℕ), D.SmallRangeSequence U y → D.subalgebra_compatibility U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → BoundedTranscendenceData D (D.norm_kronecker_eq_mul M) U y ((B + M + 2) ^ c)
def polynomial_degree_relation_condition : Prop := ∀ D, has_valuation_pullback_bounds D → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.dyadic_quadratic_valuation_bound V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  D.lie_subspace_compatible V y → D.subalgebra_compatibility V B' → D.Hom D δ → polynomial_ideal_point_set_condition N δ → BoundedTranscendenceData D (D.norm_kronecker_eq_mul (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, BoundedAlgebraicInteger X (P.coeff μ)) ∧ ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (aeval_eq_zero_iff_of_prime_relation δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₀ x)
      (SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₁ (aeval_eq_zero_iff_of_prime_relation δ x))) (q i)) P = 0
end finite_scale_index.indexed_polynomial_row
