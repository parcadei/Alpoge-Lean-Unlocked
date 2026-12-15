import P.DefinableCoordinateBounds_M95363
import P.ExistsBoundedAnnihilatorOfAeval_M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv exists_monic_division_degree_bound)
open IntegralValuations_3 (val_166)
open Top (BoundedLieFiltration)
def separable_minpoly_matrix_criterion : Prop := ∀ n, PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds n) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ (δ : transform_compatible n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : transform_compatible n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ rational_polynomial_condition (definable_coordinate_bounds δ) P
def minimal_polynomial_condition_4 : Prop := integral_polynomial_condition_9 → field_valuation_bound → hypersurface_data → separable_minpoly_matrix_criterion
def uniform_adic_matrix_torsion_exponent : Prop := ∀ (n r : ℕ) [Fact r.Prime], PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds r)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ (ζ : transform_compatible n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
end finite_scale_index.has_prescribed_valuation_exponents
