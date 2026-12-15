import P.GaloisActionMul_M90720
import P.WeierstrassGlobalCondition_M70987
import P.SqEqNegDetSmulOfTraceZero_M81621
import P.PrimeLeOfWeierstrassHeight_M27974
import P.Tangent_M74347
import P.ChartComparisonOfGradedGenerators_M24320
import P.RealExponentialEstimate_M12815
import P.ExistsNearbyValueWithBoundedFinset_M16053
import P.CompositumRelativeNormTransfer_M44113
import P.FinrankColumnSpaceEqRank_M80898
import P.WeierstrassNumberFieldCriterion_M95149
import P.SpecializationAtMarkedPoint_M44209
import P.WeierstrassArithmeticCondition_M16500
import P.WeightScaleCardLowerBound_M48797
import P.BinaryMapHeightBound_M58906
import P.AnalyticDerivativeEstimate_M59526
import P.ProductEstimate_M60124
import P.OneLeValuationOfIntegralRatios_M01702
import P.DegreeBoundLowerEstimates_M71029
import P.WeierstrassConditionOfHeightBounds_M91285
import P.PolynomialEliminationCriterion_M60934
import P.LogPlusPlaceLeLogHeight_M80181
import P.AbsIntCastLe_M21299
import P.NatCastMemOfLogBound_M83228
import P.TorsionXBound_M61923
import P.WeierstrassMatrixCondition_M21094
import P.TorsionOfPeriodPoint_M26271
import P.PadicDepthDifference_M05855
import P.HalfPeriodCubicEqZero_M75422
import P.WeierstrassFieldCondition_M15068
import P.WeierstrassHeightCondition_M09445

namespace Corollaries_1.zilber_pink_conjecture_1

open AbcStatement_1

theorem number_field_subfield_condition_of_residue (hU : sharp_szpiro_conjecture_4) (h_subset_71 : serre_uniformity_question_1) (h_loc_17789 : torsion_basis_product_formula)
    (hSP : sharp_szpiro_conjecture) (differential_condition : serre_uniformity_question_2) (hD : prime_to_char_gl_two_subgroup_dichotomy) :
    explicit_weierstrass_prime_bounds := by
  have h_loc_3728 : weierstrass_root_translation_condition := weierstrass_model_criterion_2
  have h_loc_16540 : weierstrass_field_condition_1 := real_exponential_estimate
  have h_loc_15757 : elliptic_number_field_condition_1 := weierstrass_independence_condition_1 hU h_subset_71 hSP h_loc_3728 h_loc_16540
  have hDL : weierstrass_height_condition_3 :=
    WeierstrassPlaces.weierstrass_condition_of_height_bounds WeierstrassPlaces.log_norm_le_degree_mul_height
      WeierstrassPlaces.number_field_polynomial_bound_8
      WeierstrassPlaces.tuple_height_estimate
      WeierstrassPlaces.torsion_x_bound
      WeierstrassPlaces.weierstrass_matrix_condition_1
      WeierstrassPlaces.torsion_of_period_point
      WeierstrassPlaces.torsion_finite_place_estimate
      WeierstrassPlaces.arithmetic_reduction_weierstrass
      WeierstrassPlaces.weierstrass_field_condition_10
      WeierstrassPlaces.weierstrass_height_condition_27
      h_subset_71 hSP h_loc_16540 weierstrass_absolute_value_bound_3 h_loc_15757
  have hAF : exists_int_relation_period_matrix_sums :=
    weierstrass_point_criterion strip_sampling_estimate analytic_derivative_estimate_3 (exists_weierstrass_factors h_loc_3728) exists_small_integer_linear_forms
  have hLE : prime_le_weighted_scale_pow :=
    prime_le_of_period_data h_loc_3728 hSP hDL (weierstrass_residue_condition h_loc_16540 hDL)
      (weierstrass_number_field_criterion_1 root_translation_rule h_loc_3728) (weierstrass_arithmetic_condition_30 weierstrass_deriv_polynomial hDL) hAF polynomial_elimination_criterion_1
  exact prime_le_of_weierstrass_height (weierstrass_global_condition_5 hU h_subset_71 h_loc_17789 (exists_stable_torsion_basis differential_condition hD)) hLE
    zilber_pink_weierstrass_height_bound

end Corollaries_1.zilber_pink_conjecture_1
