import P.ExistsSubstHomPreservingConstant_M19671
import P.IsIntegralOfPrimeLocalTests_M99117
set_option autoImplicit false

namespace UniformPoints_1.PolynomialAdjoin_1
theorem sym : UniformPoints_1.substitution_intermediate_valuation_condition := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := prime_specialization_of_uniformizer hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end UniformPoints_1.PolynomialAdjoin_1
