import P.IntegerHeightMulLe_M88593
import P.ExistsPositiveCongruentLogApprox_M66917
import P.SupportCardLeOfTotalDegree_M09776
import P.DenLeCoordinateBound_M89734
import P.FiniteSupportPadicValRat_M02221
import P.ExistsHomogeneousExtension_M23914
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.DisjointAverageNormDistBounds_M58801

section

namespace ExplicitBounds_1.weighted_order_bound


theorem iterated_degree_bound : IntegralPolynomialModel.matrix_image_polynomial_specialization_condition :=
    fun _ _ F z _ _ _ hF hA hB hc hz => polynomial_evaluation_growth_bound F z hF hA hB hc hz

theorem symplectic_ideal_parameter_criterion : IntegralPolynomialModel.polynomial_coordinate_hypothesis_1 := fun _ E _ hd hX => exists_positive_congruent_log_approx E hd hX

theorem integral_model_arithmetic_polynomial_condition : IntegralPolynomialModel.bounded_common_denominator :=
    fun _ _ t _ hB hB₀ => exists_common_denominator_of_log_height t hB hB₀

theorem commuting_nilpotent_derivation_reduction : IntegralPolynomialModel.polynomial_evaluation_condition_25 :=
    fun _ _ cls _ _ _ hb eventually_det_norm_controls_sum hd => exists_positive_bezout_data cls hb eventually_det_norm_controls_sum hd

theorem integral_model_prime_criterion : IntegralPolynomialModel.polynomial_relation_condition_119 :=
    fun _ _ cls _ _ hx hy => valuation_log_sum_mul cls hx hy

end ExplicitBounds_1.weighted_order_bound
