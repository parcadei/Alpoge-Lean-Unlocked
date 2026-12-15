import P.ExistsRingMapsWithNilpotentImages_M58304
import P.AnalyticLocalSection_M21610
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def polynomial_specialization_condition_37 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ PolynomialMatrix_4.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ InvariantOrthogonalityConditions g c c' η

end SiegelGeometry
