import P.ExistsIntegralModelAtLevel_M90412

namespace w_arith.ValuedFieldExtensions_5

open NumberField IsDedekindDomain

def dedekind_arithmetic_condition_54 : Prop := ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧
  exists_integral_model_at_level C (l.valuation ℚ).valuationSubring 1 ∧ ¬exists_integral_model_at_level C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.frobenius_lift_condition (l.valuation ℚ).valuationSubring

end w_arith.ValuedFieldExtensions_5
