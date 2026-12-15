import P.DifferentialHeightData_M93254
import P.ExistsBoundedAnnihilatorOfAeval_M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E
open Matrix Complex NumberField Filter Topology
def galois_descent_condition : Prop := PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.BoundedCoefficientFamily.top) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ c
end finite_scale_index.E
