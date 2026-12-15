import P.DerivedDegreeBoundInequalities_M30931
import P.ExistsFieldMapOfNotFinite_M52054
import P.ModularSizeMulLe_M88334
import P.NumberFieldPolynomialEstimate_M66675
import P.IntegralPolynomialSpecializationEstima_M96639
import P.LocalPolynomialHeightNonneg_M24930
import P.IndexedPresentationEstimate_M42582
import P.HeightZero_M23238
import P.NumberFieldIntegralCondition_M15688
import P.PolynomialComputability_M83964
import P.VojtaConjectureHolds_M69347
import P.NumberFieldLogBound_M52806

namespace w_arith.AllDegreesForm_1
open w_arith.D

theorem combined_growth_estimate {B : ℕ → ℕ} (hB : polynomial_height_bound_5 B) : uniform_integral_parameter_bound (combined_growth_bound_1 B) :=
  number_field_integrality_property_2 _ _ _ _ _ vojta_conjecture_holds_2 rational_projective_image_criterion exists_field_map_of_not_finite combined_degree_integrality_bound number_field_polynomial_estimate_41 polynomial_computability hB

theorem independent_sum_pair_of_polynomial_bound {B : ℕ → ℕ} (hB : polynomial_height_bound_5 B) :
    independent_sum_pair_condition fun a N _ => 9 * combined_growth_bound_1 B a N * (combined_growth_bound_1 B a N).factorial :=
  integral_polynomial_condition_64 _ number_field_log_bound_7 (combined_growth_estimate hB)

theorem diagonal_combined_growth_bound {B : ℕ → ℕ} (hB : polynomial_height_bound_5 B) (hU : PlaneModel_1.placewise_absolute_value_bound)
    (hG : PlaneModel_1.tower_height_condition) (hC : PlaneModel_1.height_le_or_exists_specialized_root) (hD : PlaneModel_1.number_field_extension_condition)
    (hO : PlaneModel_1.power_monomial_condition) : integral_bound_condition_3 (diagonal_growth_bound_3 (combined_growth_bound_1 B)) :=
  number_field_integral_condition_1 _ vojta_conjecture_holds_2 (ring_of_integers_criterion_1 number_field_polynomial_property_11 hU hG hC hD hO)
    (combined_growth_estimate hB)

end w_arith.AllDegreesForm_1
