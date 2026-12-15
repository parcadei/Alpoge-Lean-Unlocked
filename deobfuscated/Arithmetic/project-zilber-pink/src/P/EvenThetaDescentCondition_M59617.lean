import P.NumberFieldApproximationData_M32103
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalNumberFieldEstimate_M25263
import P.ValuativeIdealCondition_M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations_3
open Matrix Complex IsHypersurfacePresentation NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 matrix_sequence_congruence exists_monic_division_degree_bound WeightedLieBasis)
open MatrixReduction (Num_100 ProjectiveBoxChart WeightedIrreducibilityBounds EquivariantDomainMap)
def even_theta_descent_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r₀))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 37) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r₀))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 37) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c' : ℕ) => PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r₀))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 37) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (ζ : ℂ) => 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : Pad_200 p) y γ, val_166 v → WeightedIrreducibilityBounds D r₀ y → ConjugatePeriodLattice r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Num_100 (S.C D) v y →
    (S.C D).GaloisLevelCompatibility v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ PolynomialMethods.ArithmeticPolynomial_4.local_matrix_condition p (p ^ c') δ
variable {n l : ℕ} (H : WeightedLieBasis n l) (Λ : growth_subalgebra.IntegralLieBracketBasis l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def number_field_valuation_hypothesis_9 : Prop := growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, growth_subalgebra.is_valuation_uniformizer O ϖ → growth_subalgebra.AffineRelationSystem c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → NumberFieldApproximationData H Λ O.toSubring ϖ μ b →
    NumberFieldApproximationData H Λ O.toSubring ϖ μ (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * b * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ growth_subalgebra.G H Λ O.toSubring, ∀ u, w * H.exists_uniform_valuation_bound_of_is_algebraic μ u = H.exists_uniform_valuation_bound_of_is_algebraic μ' u * w) ∧ weighted_integrality_condition H Λ O.toSubring ϖ ν k₀ ∧
      weighted_integrality_condition H Λ O.toSubring ϖ (ν + μ') k ∧ weighted_integrality_condition H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ * k'
def number_field_valuation_bound_condition : Prop := growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  growth_subalgebra.AffineRelationSystem c O.toSubring → ∀ ν k, weighted_integrality_condition H Λ O.toSubring ϖ ν k → ∃ B : transform_compatible _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ growth_subalgebra.T H O.toSubring ∧
    weighted_integrality_condition H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B
end finite_scale_index.IntegralValuations_3
