import P.ModelLiftingPrinciples_M83199
import P.LaurentSeriesSmulEqMul_M17460
import P.ConstantCoeffAevalRatMvPolynomial_M28001
import P.PderivAevalOfDelta_M34308
import P.LaurentDerivativeCoeff_M67517
import P.AevalScaledAlgebraMapOfHomogeneous_M27041

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

theorem discriminant_estimate : discriminant_condition_1 := by
  intro cells δ R _ G hG
  refine ⟨has_ideal_factorization_1.exists_etale_chart_at_infinity δ G hG, fun x X ρ hX => ⟨fun y => PolynomialReduction_7.mem_iff_plane_parametrization X y,
    fun R' _ φ => LaurentEvaluation.etale_chart_series_map hX R' φ, fun μ Φ hΦ => LaurentEvaluation.exists_etale_series_lift hX hΦ,
    fun M c G' hG' => DifferentialIntegration.number_field_absolute_value_comparison_2.witt_coordinate_polynomial_condition.lift_of_linear_change G G' x X ρ hX M c hG',
    fun hR hx hg X' ρ' hX' => MvPolynomialCoeffMap.compare_etale_chart_series cells hR hG hX hX' hx hg⟩⟩

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
