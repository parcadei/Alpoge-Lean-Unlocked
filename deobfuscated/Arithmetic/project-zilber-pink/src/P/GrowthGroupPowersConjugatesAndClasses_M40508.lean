import P.ExistsCompatibleLevelOperators_M83538
import P.ExistsBoundedAnnihilatorOfAeval_M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix
open Lie (ProductFieldAutomorphism)
def growth_group_powers_conjugates_and_classes : Prop := ∀ n l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l), growth_subalgebra.Std H → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (N : ℕ) => 0 < N ∧ (∀ g : transform_compatible n ℂ, ProductFieldAutomorphism H.L g → g ^ N ∈ growth_subalgebra.G H ⊤ ⊤ ∧
  ∀ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ growth_subalgebra.G H ⊤ ⊤) ∧
  ∃ cl : transform_compatible n ℂ → Fin N, ∀ g g', ProductFieldAutomorphism H.L g → ProductFieldAutomorphism H.L g' → cl g = cl g' → g * g'⁻¹ ∈ growth_subalgebra.G H ⊤ ⊤
def polynomial_matrix_condition_1 : Prop := ∀ n (L : IntegralLieBracket n), (scaled_mul_mem_filtration L ℚ).det ≠ 0 → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds L)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : complex_coordinate_condition n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : complex_coordinate_condition n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
end finite_scale_index.RankedValueSpace
