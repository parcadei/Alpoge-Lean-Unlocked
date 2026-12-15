import P.LocalNumberFieldEstimate_M99302
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.ValuativeIdealCondition_M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing PowerSeries
variable {Λ : IntegralLieBracketBasis l}
theorem determinant_bounds_of_standard_form (reg : twisted_matrix_intertwining_condition) (σ : Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    SeparatedWeightHypotheses H k ∧ SeparatedWeightBounds H k ∧ ∀ Λ, exists_local_projective_coordinates_mod_x H k Λ :=
  by
  obtain ⟨c, a, b⟩ := σ.standard_determinant_equations
  obtain ⟨d, _, e⟩ := reg n l H σ
  exact ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (binary_lie_comparison_property.affine_relations_top_of_factorial_unit (binary_lie_comparison_property.is_unit_factorial_of_le_1 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : SeparatedWeightHypotheses H k) (δ : SeparatedWeightBounds H k)
include γ δ
variable [IsAlgClosed k] (weierstrass_invariants_and_torsion_mem : exists_local_projective_coordinates_mod_x H k Λ)
include weierstrass_invariants_and_torsion_mem
omit γ δ weierstrass_invariants_and_torsion_mem
end finite_scale_index.growth_subalgebra
