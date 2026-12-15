import P.WeightedProductLeOfBounds_M82275

namespace w_arith.ValuedFieldExtensions_5

open NumberField IsDedekindDomain

def exists_curve_without_frobenius_lift : Prop := ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧
  valuation_threshold_condition C (l.valuation ℚ).valuationSubring (1 / 2) ∧ ¬exists_integral_model_at_level C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.frobenius_lift_condition (l.valuation ℚ).valuationSubring

end w_arith.ValuedFieldExtensions_5
