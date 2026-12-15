import P.CubicSplittingBound_M23170
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExplicitInequalities_M50284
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
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 S : Set (Fin l → ℤ)} {g t : transform_compatible n R}
theorem Std.invariant_correspondence_bound (σ : Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ (∀ {i j m ν}, InvariantPolynomialCorrespondence H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → SeparatedWeightHypotheses H R :=
  PolynomialMethods.ArithmeticPolynomial_4.exi_101 1 σ.exists_uniform_factorial_threshold fun _ => PolynomialMethods.ArithmeticPolynomial_4.weighted_basis_extension_bound σ.exists_uniform_factorial_threshold (PolynomialMethods.growth_subalgebra.exists_positive_level_bound σ)
theorem ring_matrix_property : root_element_product_factorization :=
  PolynomialMethods.ArithmeticPolynomial_4.determinant_equations_of_frame number_field_valuation_condition_holds_1 (PolynomialMethods.growth_subalgebra.uniform_bound_of_galois_measure PolynomialMethods.ArithmeticPolynomial_4.graded_fraction_generators_exist).rel
end finite_scale_index.growth_subalgebra
