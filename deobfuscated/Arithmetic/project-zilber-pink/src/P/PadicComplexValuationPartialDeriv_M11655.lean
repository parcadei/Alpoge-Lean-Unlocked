import P.PadicComplexValuationPartialDeriv_M59422
import P.GeneratedFunctionAlgebra_M06266
import P.PairedCoreHypotheses_M72674
import P.NormBoundOfValuationCondition_M32737

namespace PolynomialMethods.J
theorem padic_complex_valuation_partial_deriv (h : ArithmeticDifferentials.FiniteScaleHypotheses) : CoreConstructions.PairedCoreHypotheses := ⟨h.padic_complex_valuation_partial_deriv.valuation_subring_coordinate_criterion, h.padic_complex_valuation_partial_deriv.ch⟩
theorem valuation_lifting_of_independent_triple (h : ArithmeticDifferentials.FiniteScaleHypotheses) : X.saturation_equivalence_for_tripotent_data := fun _ b =>
  ⟨b, ⟨24, le_trans (by decide) b, h.ch⟩, 2, le_trans (by decide) b, fun k _ _ => SiegelGeometry.ArithmeticMatrixTheory.IntegralPlaces.P.log_discr_le_finrank_sq_mul_sum_log_primes k⟩
end PolynomialMethods.J
