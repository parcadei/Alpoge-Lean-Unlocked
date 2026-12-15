import P.FiniteNormEstimateHolds_M97205
import P.LtPrimePowerWindow_M54421
import P.GroupFormSwap_M46607
import P.IteratedDerivationFinCons_M25180
import P.ModularGeneratorBoundHolds_M68058
import P.ListProductAppend_M14890
import P.FiniteRangeCriterion_M22688
import P.ResidueTripleValueEqSign_M74182
import P.LiftUnique_M45434
import P.IteratedDerivationFinCons_M68883
import P.FiniteNormConditionHolds_M40785
import P.FiniteGroupProperty_M52333
import P.IteratedDerivationFinCons_M04902
import P.FiniteSetSymmetryCondition_M07103
import P.NhdsEqMapKernel_M16411
import P.DifferentiabilityCriterion_M71184
import P.HasDerivAtAffineLine_M94063
import P.SumNormMulNormLe_M68091
import P.FiniteRealEstimate_M89545
import P.ConjugateDualListCriterion_M72822
import P.IntegralPuncturedBall_M84561
import P.FiniteLogSumBound_M62328
import P.NumberFieldExtensionPropertyHolds_M64383
import P.IntegrableOfContinuousCondition_M99028
import P.MeasureContinuityCriterion_M86016
import P.ContinuousAdjoinConditionHolds_M84604
import P.FiniteSetMeasureHolds_M86807
import P.ComplexDifferentiationProperty_M51207
import P.SubmoduleCondition_M43420
import P.KahlerPerturbation_M59047
import P.ReciprocalAffineCharts_M09067
import P.MeromorphicLogProperty_M66839
import P.IsCoveringMapOnPullback_M31859
import P.ModularCompatibilityHolds_M57731
import P.HyperbolicBoundNonneg_M13233
import P.UniformBoundOnCompactFlats_M08523
import P.WeightedContinuity_M38749
import P.MeromorphicUnitAtCuspOfRegular_M20428
import P.ValuedSubfieldProperty_M85165
import P.DifferentialContinuityCriterion_M66514
import P.LocalAnalyticEstimate_M41838
import P.SizeHypothesisHolds_M76633
import P.ExistsValuationAdaptedCoordinates_M37577
import P.DifferentialNormBound_M76175
import P.DifferentiableContinuityProperty_M71004
import P.ExistsContinuousPathLift_M06194
import P.RealContinuityCriterion_M30029
import P.FiniteMatrixMeasureProperty_M80118
import P.ContinuousMeasureEstimate_M43367
import P.InvariantCoveringOnOfUniv_M44496
import P.MeromorphicUnitAtCuspOfRegular_M13379

namespace w_arith.PolynomialLinearAlgebra_1.Order

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  finite_real_family := finite_norm_estimate_holds
  initial_condition_8 := complex_order_sum_bound
  group_of_norm_bound := group_order_criterion
  normalForm := bounded_integral_polynomial_data
  branch := modular_generator_bound_holds
  height_one_prime_tower := finite_integer_principle
  compatibility_condition_28 := finite_range_criterion
  finite_index_condition_19 := finite_index_set_property
  finite_index_condition_8 := finite_group_index_bound
  auxiliary_condition_15 := integer_group_property
  finite_coordinate_condition_6 := finite_norm_condition_holds_1
  differentiable_of_coordinate_data := finite_group_property_2
  residual := permutation_action_reduction
  norm_bound_of_differentiable := finite_set_symmetry_condition
  group_condition_2 := group_covering
  differential_condition_3 := differentiability_criterion
  log_residue_norm := analytic_norm_estimate_1
  auxiliary_condition_31 := finite_family_continuity_1
  finite_real_condition := finite_real_estimate
  initial_hypothesis_2 := continuous_differential_property
  auxiliary_hypothesis_18 := continuous_measure_property_1
  finite_log_condition := finite_log_sum_bound_3
  mass := number_field_extension_property_holds
  continuous_integrable_condition := integrable_of_continuous_condition
  diagonal_growth_bound_3 := measure_continuity_criterion
  finite_index_condition_32 := continuous_adjoin_condition_holds
  partition := finite_set_measure_holds
  compatibility_condition_8 := complex_differentiation_property
  submodule_condition_3 := submodule_condition_7
  real_finset_condition := finite_real_separation_condition
  continuous_polynomial_condition_33 := growth_bound_holds
  meromorphic_log_condition := meromorphic_log_property
  smooth_compatibility := differential_continuity_condition_21
  prime_residue_condition_57 := modular_compatibility_holds_1
  weierstrass_bound_1 := continuous_measure_principle_1
  finite_condition_of_fiber_closure := analytic_auxiliary_condition
  limit := weighted_continuity
  polynomial_result_eq_1 := abstract_relation_condition_holds
  tangent_finrank_eq_trdeg_of_adjoin_eq_top := valued_subfield_property_3
  auxiliary_condition_29 := differential_continuity_criterion_1
  comparison_condition_13 := local_analytic_estimate
  shrink := size_hypothesis_holds
  gauge := weighted_filtration_of_sharp_conductor
  connection := differential_norm_bound_1
  structural_condition_19 := differentiable_continuity_property
  matrix_index_bound_1 := path_lifting_condition
  real_continuity_condition := real_continuity_criterion
  period := finite_matrix_measure_property
  regularity_condition := continuous_measure_estimate_2
  stable_lift_of_fibre_and_high := meromorphic_continuation_criterion
  meromorphic_of_differential_coordinates := polynomial_differentiation_principle

theorem polynomial_evaluation_1 : polynomial_evaluation_condition_6 := polynomial_evaluation_of_model_lifting model_lifting_principles_1

end w_arith.PolynomialLinearAlgebra_1.Order
