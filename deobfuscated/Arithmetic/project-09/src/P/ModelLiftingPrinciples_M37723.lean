import R.SchemeSectionProperty_M68094
import P.ModelLiftingPrinciples_M10083
import P.BombieriLangConditionHolds_M75170
import P.AnalyticMatrixProperty_M58459
import P.AnalyticDifferentialConditionHolds_M44634
import P.AnalyticOnNhdOfDifferentiableOn_M24780
import P.ContinuousMeasurePrinciple_M23887
import P.ContDiffRadicalCertificate_M09143
import P.AnalyticRegularity_M44922
import P.BoundedOfCompactlySupportedVariation_M73057
import P.HermitianQuadraticFormEigenbasis_M59291
import P.EnnrealMulLeMulLeft_M10707
import P.BallExponentialIntegralBound_M89559
import P.ContDiffIntertwiner_M74910
import P.ExistsIndependentLinearProjections_M18366
import P.WeakDerivativeConvolution_M09844
import P.DifferentialContinuityCondition_M86205
import P.AnalyticUniqueness_M24619
import P.SecondFormAdd_M26759
import P.RadicalCertificateLeCardCube_M29722
import P.HyperbolicBoundNonneg_M16641
import P.AmbientConditionHolds_M16903
import P.EventuallyClosedBallMeasureLt_M05475
import P.AnalyticDifferentiabilityProperty_M16648
import P.AnalyticRegularityConditionHolds_M32358
import P.HyperbolicBoundNonneg_M88506
import P.ScaledSquareLt_M66517
import P.ContinuousDerivativeCondition_M85524
import P.HyperbolicBoundNonneg_M38911
import P.DifferentialContinuityCriterion_M21048
import P.DifferentialMeasureCondition_M37248
import P.HyperbolicBoundNonneg_M08325
import P.LinearIndependentOfLocalMatrix_M93526
import P.PowDvdOfMemSupSpan_M43929
import P.AuxiliaryConditionValid_M15675
import P.ContinuousComplexCoordinateFunction_M88190
import P.HyperbolicBoundNonneg_M81496
import P.MeromorphicAtCuspApply_M70361
import P.FgAdjoinAndIsTranscendenceBasis_M29872
import P.LinearIndependentOfDualDerivations_M95951
import P.HeightBoundOfLocalBounds_M19982
import P.HyperbolicBoundNonneg_M30554
import P.AnalyticDerivativeCondition_M78191
import P.AnalyticDifferentialConditionHolds_M34008
import P.RadicalBoundPosOfUnit_M91776
import P.AuxiliaryHypothesisHolds_M74192
import P.HermitianGramApply_M21330
import P.QuadraticCoeffAbsLe_M36223
import P.LatticeWeightSumNonneg_M35120
import P.AnalyticAtMvPolynomialEval_M43352
import P.ExistsEmbeddingTensorRetraction_M59245
import P.BaseHypothesisHolds_M01808
import P.IntegralDerivativeLeMul_M74174
import P.RadicalBoundPosOfUnit_M35954
import P.LiftingPrincipleHolds_M45481
import P.HyperbolicBoundNonneg_M55767
import P.BlockWeightSum_M54398
import P.ContinuousComplexCoordinateFunction_M58612
import P.RadicalBoundPosOfUnit_M28476
import P.BombieriLangHeightOfLocal_M24815
import P.ContDiffRadicalCertificate_M50504
import P.RadicalBoundPosOfUnit_M73636
import P.EvalSmulOfHomogeneousTernary_M28977
import P.HyperbolicBoundNonneg_M97109
import P.GrowthConditionHolds_M38181
import P.HyperbolicBoundNonneg_M19750
import P.AssociatedRingIdealProperty_M10805
import P.ExistsChartRatioWitness_M88406
import P.IdealSheafLiftingCriterion_M82129
import P.GaloisRestrictionProperties_M19316
import P.GradientVarSubOne_M53121
import P.AevalCompAlgHom_M85454
import P.AevalSmulOfIsHomogeneous_M46005
import P.Constants_M77905
import P.DivMemOfMaximalValuation_M21483
import P.MultivariatePolynomialCondition_M78744
import P.PolynomialRelationCondition_M58331
import P.PrimeIdealOfPrincipalKernel_M49577
import P.DerivationMvPolynomialAeval_M02277
import P.PolynomialAbsoluteSizeNonneg_M55136
import P.IntegralPolynomialExtensionLemma_M21594
import P.ApproximationHypothesisHolds_M11303
import P.CertificateConsOne_M40501
import P.ExistsLipschitzRemainder_M18897
import P.PolynomialRelationOfDedekindHypotheses_M56134
import P.CeilIntervalBounds_M55667
import P.EvalMapAlgebraMapEqAeval_M65620

namespace w_arith.Hyperbolic_1

theorem exists_scheme_model : ∃ R : SchemeGeometry_7.scheme_family.{0}, SchemeGeometry_7.scheme_ring_condition_2 R :=
  SchemeGeometry_7.scheme_section_property.imp fun _ h => h.1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  analytic_matrix_condition_11 := analytic_matrix_property
  real_log_condition := analytic_differential_condition_holds_1
  analytic_measure_law := analytic_measure_bound_1
  structural_condition_22 := continuous_measure_principle_2
  scaled_weight_operator := comparison_hypothesis_holds
  polynomial_measure_data := analytic_regularity_2
  differential_data_1 := exists_continuous_measure_data
  base_condition_9 := finite_matrix_condition_38
  number_field_polynomial_data_8 := lifted_complexity_estimate
  measure_continuity_data := measure_bound_of_estimates
  real_exp_condition := real_exponential_condition
  base_condition_8 := weighted_derivative_estimate_of_auxiliary_bounds
  compatibility_condition := analytic_differential_of_measure_and_regularity
  auxiliary_condition_12 := differential_continuity_condition_4
  differential_data_2 := analytic_uniqueness
  auxiliary_condition_11 := differential_continuity_condition_37
  initial_condition_7 := continuous_measure_principle
  regularity_condition_1 := matrix_linear_independence_property
  continuous_measure_data_1 := ambient_condition_holds
  index_condition_4 := exists_disjoint_ball_packing_of_volume_ne_zero
  auxiliary_property := analytic_differentiability_property_1
  analytic_differential_condition_63 := analytic_regularity_condition_holds_3
  local_trivialization_of_constant_fibers := box_probability_space
  exists_real_pair_transform_of_imaginary_part := analytic_comparison_condition_holds
  local_condition_3 := continuous_derivative_condition_9
  polynomial_differential_data := polynomial_bound_from_box_measure
  global_condition_2 := differential_continuity_criterion
  pointwise := differential_measure_condition_6
  base_condition_25 := analytic_measure_estimate_4
  analytic_polynomial_condition_23 := analytic_differentiability_7
  dual_analytic_derivative_bound := boundedness_property
  structural_condition_14 := auxiliary_condition_valid
  differential_integrability := differential_integrability_1
  core_condition_17 := uniform_bound_condition_holds
  finite_type_condition_9 := finite_differential_condition_holds
  idempotent := finite_matrix_identity_1
  structural_condition_2 := polynomial_measure_estimate
  structural_compatibility_1 := finite_reduction_condition_holds
  regular := polynomial_relation_principle_holds
  analytic_condition_4 := analytic_derivative_condition_96
  continuous_differential_data := analytic_differential_condition_holds_3
  compatibility_condition_25 := analytic_continuity_condition_62
  continuous_polynomial_data := auxiliary_hypothesis_holds
  theta_table_of_lists := polynomial_elimination_condition_holds_8
  regularity_condition_4 := hermitian_potential_estimate
  base_property_1 := integral_comparison
  exists_chart_for_parameter_fiber := analytic_continuity_condition_holds
  families := norm_dot_product_structural_hypothesis_holds
  continuous_measure_data := base_hypothesis_holds_1
  analytic_integrability := analytic_integrability_holds
  analytic_differential_data_5 := uniform_analytic_comparison
  compatibility_condition_3 := lifting_principle_holds
  integer_polynomial_height_1 := auxiliary_condition_holds_3
  auxiliary_hypothesis_16 := analytic_estimate_holds
  structural_condition_11 := approximation_condition_holds
  extension_condition_4 := comparison_principle_holds
  extend := bombieri_lang_height_of_local
  initial_condition_9 := structural_hypothesis_holds
  base_condition_4 := continuous_differential_estimate
  prime_level_bound_of_quaternary_bound := projective_chain_condition_holds
  meromorphic_analytic_data := basic_condition_holds_1
  comparison_condition_2 := growth_condition_holds
  differential_polynomial_condition_3 := polynomial_differentiability_criterion
  scheme_field_condition := scheme_field_result
  ideal_field_condition := ideal_field_criterion
  compatibility_condition_12 := scheme_condition_holds_1
  core_hypothesis_19 := scheme_auxiliary_of_local exists_scheme_model
  algebra_condition_5 := bombieri_lang_conjecture_holds_3
  birational := is_birational
  dominating_transcendence_basis_holds := exists_dominating_transcendence_basis
  auxiliary_condition_41 := intermediate_field_independence_2
  field_algebra_condition_1 := valuation_regularity_criterion
  polynomial_condition_13 := multivariate_polynomial_condition_9
  initial_condition_6 := polynomial_relation_condition_103
  continuous_polynomial_condition_33 := growth_bound_holds
  polynomial_condition_8 := polynomial_degree_property_2
  auxiliary_condition_2 := polynomial_property_holds_1
  field_ring_condition_5 := field_normalization_criterion
  auxiliary_condition_26 := approximation_hypothesis_holds
  coherence_condition := descent_condition_holds
  closure_condition := independence_condition_holds
  exists_supported_symplectic_reduction := polynomial_relation_of_dedekind_hypotheses
  core_compatibility_5 := polynomial_coordinate_condition_17
  bombieri_lang_reduction_holds := polynomial_family_condition_1
  bombieri_lang_height_bound_holds := nonvanishing_condition_holds

theorem bombieri_lang_reduction_holds : bombieri_lang_reduction := (dyadic_derivation_of_model_lifting model_lifting_principles_1 bombieri_lang_condition_holds_4).1

theorem bombieri_lang_height_bound_holds : bombieri_lang_height_bound_1 := (dyadic_derivation_of_model_lifting model_lifting_principles_1 bombieri_lang_condition_holds_4).2

end w_arith.Hyperbolic_1
