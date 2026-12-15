import P.PolynomialAndValuationBounds_M85002
import P.MultivariateElimination_M42007
import P.WittPolynomialFiltrationBound_M53060
import P.WittPolynomialFiltrationBound_M73606
import P.PadicEstimateOfElimination_M59744

namespace w_arith.AllDegreesForm_1.DifferentialHypotheses

theorem number_field_polynomial_property_holds_1 : number_field_polynomial_property := padic_estimate_of_elimination MultivariateElimination.multivariate_elimination MultivariateElimination.witt_polynomial_relation_condition MultivariateElimination.witt_lift_eval_mem_weight_filtration
  fun d n M p _ hp => ConstantTuple_1.uniform_weight_filtration_bound d n M p hp _

open Ari_102.Pri_101.PolynomialElimination_2 in
theorem uniform_ternary_bound_min_complexity_fueter_polya : uniform_ternary_bound fun d n M => min (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n M) (ConstantTuple_1.fueter_polya_parameter_bound d n M) := by
  refine padic_estimate_of_elimination MultivariateElimination.multivariate_elimination MultivariateElimination.witt_polynomial_relation_condition MultivariateElimination.witt_lift_eval_mem_weight_filtration fun d n M p _ => ?_
  rcases le_total (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n M) (ConstantTuple_1.fueter_polya_parameter_bound d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => MultivariatePolynomialCoefficients.eq_zero_of_witt_weight_filtration_tests d n M p hp _ θ Q hθ
      (mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple_1.uniform_weight_filtration_bound d n M p hp _

end w_arith.AllDegreesForm_1.DifferentialHypotheses
