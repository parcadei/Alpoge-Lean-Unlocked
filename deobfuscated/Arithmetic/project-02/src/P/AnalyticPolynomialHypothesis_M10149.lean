import P.ExistsChartForParameterFiber_M78473
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
open CategoryTheory AlgebraicGeometry SmoothCurve_1

def analytic_polynomial_hypothesis_6 : Prop := curve_model_principle fun {E A} _ _ _ _ C _ {𝒳} f i =>
  ∀ y, (f y).asIdeal = ⊥ → (f.stalkMap y).hom.FormallySmooth

theorem reduce (exists_map_of_projective_relations : CurveArithmeticHypotheses) (hint : Integral) (hgen : analytic_polynomial_hypothesis_6) : dedekind_ideal_condition_6 := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm U δ hc y hy
  obtain ⟨hI, e, -, he, -, -, -⟩ := hint E A C 𝒳 f i hm
  have key := exists_chart_for_parameter_fiber exists_map_of_projective_relations C f e he U δ hc y hy
  exact ⟨key, fun h0 => key.mp (hgen E A C 𝒳 f i hm y h0)⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
