import P.EtaleSolutionProductRatio_M43977
import P.TrdegOfIndependentCoordinatePolynomial_M49287
set_option autoImplicit false

namespace UniformBounds_1.ParameterFiberCharts

theorem exists_chart_for_parameter_fiber : UniformBounds_1.valuation_subring_cover_condition := by
  intro F K _ _ _ _ _ κ _ _ z D exists_valuation_comparison_family O o a a0 u m
  obtain ⟨l, e, h, p, ⟨δ, q⟩, r, s, t⟩ := exists_quartic_duplication_matrix exists_valuation_comparison_family.tb exists_valuation_comparison_family.dual o a0 m
  exact ⟨l, e, h, δ, ⟨⟨one_ne_zero, fun j => (p j).1⟩, ⟨⟨none, rfl⟩, fun j => ⟨some j, (one_mul _).symm⟩⟩, q, r⟩, fun j => (p j).2, s, t⟩

end UniformBounds_1.ParameterFiberCharts
