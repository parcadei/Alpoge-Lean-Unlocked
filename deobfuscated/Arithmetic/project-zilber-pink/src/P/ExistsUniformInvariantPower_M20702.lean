import P.ExistsResidueSpecialization_M20525
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.FactorialPowFixesDependentElement_M84874
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Polynomial IntermediateField NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 exists_monic_division_degree_bound)
open IntegralValuations_3 (val_166)
open Top (BoundedLieFiltration)
open Top.AbsoluteValueExtension
variable {k E : BoundedLieFiltration} {σ τ : InvariantTensorStabilizer} {p : ℕ} {v : Pad_200 p}
theorem exists_uniform_invariant_power (E : BoundedLieFiltration) [FiniteDimensional ℚ E] : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds E) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun N => 0 < N ∧ ∀ σ : InvariantTensorStabilizer, bou_100 E (σ ^ N) :=
  PolynomialMethods.ArithmeticPolynomial_4.exi_101 1 (exists_uniform_stabilizer_power E) fun R b ⟨r, l, z, a, e⟩ => ⟨_, PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 0) b l, r.factorial_pos, e ▸ PolynomialMethods.ArithmeticPolynomial_4.Pol_101.intermediate_field_matrix_bound_1 r z a⟩
end finite_scale_index.has_prescribed_valuation_exponents
