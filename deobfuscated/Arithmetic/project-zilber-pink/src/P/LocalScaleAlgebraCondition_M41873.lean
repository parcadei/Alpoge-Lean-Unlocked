import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.FormalPointLift_M42851

set_option autoImplicit false
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index finite_scale_index.PadicLieComparison PolynomialMethods.Y
def local_scale_algebra_condition [LocalScaleSystem] : Prop := ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (s : RankedValueSpace.HomogeneousMonomialCircuit) {K N} (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) [FiniteDimensional ℚ K] {ζ : ℂ}, IsAlgebraic ℚ ζ →
  let S := (WeightedIrreducibilityBounds C).eve_100 ((WeightedIrreducibilityBounds s).eve_100 ((WeightedIrreducibilityBounds g).eve_100 (WeightedIrreducibilityBounds ζ)))
  determinant_product_equations S (arithmetic_function_family_of_intertwining 1) WeightedIrreducibilityBounds fun n : ℕ => determinant_product_equations S (arithmetic_function_family_of_intertwining 1) WeightedIrreducibilityBounds fun c : ℕ => ∃ r : Fin n → g.R,
    (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.power_series_evaluation_condition x y E → C.GeneratedFunctionAlgebra k y →
      C.arithmetic_point_condition k y η → ∃ k' : H.Equ_100, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ tangent_size (c * (η + 1)) (i.elim ζ (x ∘ r))
end PolynomialMethods.ArithmeticPolynomial_4
