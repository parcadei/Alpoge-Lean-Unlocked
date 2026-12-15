import P.ExistsBoundedDegreeMap_M97223
import P.AevalPderivPolynomialAeval_M79748

namespace SmoothHypersurfaces_1

theorem regular_derivation : RegularDerivation := by
  intro k A ι _ _ _ _ _ y D t
  obtain ⟨c, B, constantZero_1, d⟩ := FiniteProductDerivative.all D t
  refine ⟨c, 2 * B * (c + 1), by positivity, fun φ R r l => FiniteProductDerivative.exists_integral_curve_on_compact (by positivity) φ fun a => ?_⟩
  obtain ⟨e, b, h⟩ := FiniteProductDerivative.ex t a
  exact h.pol_100 constantZero_1 d φ r l

end SmoothHypersurfaces_1
