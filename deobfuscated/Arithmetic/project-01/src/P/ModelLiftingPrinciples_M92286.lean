module
public import P.ExistsCountableCompatibleExtension_M72998
public import P.ComplexSubfieldExtension_M92927
public import P.ExistsFiniteMatrixPresentation_M03512
public import P.DerivationMemIntermediateField_M12514
public import P.DifferentialMemClosureOfUniformizer_M74839
public import P.IntegralPolynomialExtensionLemma_M79073
public import P.ValuationEvalLtOne_M90791
public import P.NormalizedCoeffAutomorphism_M79805
public import P.ExistsCommonNumberField_M72384
public import P.StalkClosedPointToApply_M67131
public import P.FiniteBoundOfIntegralHypotheses_M47466
public import P.DedekindConditionOfFiniteBounds_M98655
public import P.ExistsCommonNumberField_M80828
public import P.AdjoinEqTopOfConsecutiveOrders_M60465
public import P.OrbitLabelOfIntegrality_M67899
public import P.IsAlgebraicOfSubset_M29122
public import P.IntegralBasisTraceDualOrthogonality_M13542
public import P.SumMapProductsFactor_M43694
public import P.ExistsScalarPreimage_M22181
public import P.FinitePlaceAevalLeOne_M89064
public import P.CountableAdjoin_M27469
public import P.AevalScaleOfHomogeneous_M02838
public import P.ExistsAlgHomOfAlgebraicIndependent_M03291
public import P.Bounded_M39110
public import P.TangentOfValuationConditions_M36708
public import P.PolynomialRelationOfWittAndDedekind_M80137
public import P.LiftDifferentialSumEq_M93873
public import P.RegularOnSmul_M31762
public import P.FinrankDifferentialsOfDualTangents_M17695

@[expose] public section

namespace w_arith.AbelianHeights_1.RelativeForm_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  uniform_points_dedekind_property := dedekind_number_field_criterion_2
  valuation_of_minpoly := valuation_extension_of_witt
  integral_of_valuation := integrality_of_witt_homogeneity
  prime_absolute_value_condition_1 := dedekind_polynomial_property_1
  exchange := exists_witt_polynomial_witness
  decomposition := compare_absolute_values
  inertia := dedekind_condition_of_absolute_comparison
  prime_stabilizer := valuation_bound_of_ideal_bounds
  dedekind_of_integral := dedekind_condition_of_witt_homogeneity
  finite_indices_of_integral := finite_condition_of_witt_homogeneity
  refine_finite_indices := finite_bound_of_integral_hypotheses
  dedekind_of_finite_indices := dedekind_condition_of_finite_bounds
  dual_integrality_2 := extended_weight_bound
  extend_rational_coordinates := algebra_condition_of_witt_homogeneity
  invariant := orbit_label_of_integrality
  finite_data_of_polynomials := finite_bound_of_witt_witness
  number_field_finiteness_5 := number_field_finiteness_4
  polynomial_of_number_field_finiteness := number_field_polynomial_of_finite_bound
  galois_data_2 := galois_theta_forms
  integral_polynomial_of_integral := integral_polynomial_of_integer_condition
  finite_algebra_of_dedekind := finite_algebra_of_witt_and_dedekind
  finite_algebra_hypothesis := finite_algebra_property
  mapped_polynomial_witt_lift := valuation_extension_of_witt_homogeneity
  finite_valuation_condition_37 := finite_valuation_condition_25
  tangent := tangent_of_valuation_conditions
  exists_supported_symplectic_reduction := polynomial_relation_of_witt_and_dedekind
  logarithmic_error_term := number_field_condition_of_dedekind
  prime_field_constant := log_bound_of_witt_homogeneity
  dedekind_of_minpoly_and_log_bound := dedekind_bound_of_witt_homogeneity

theorem dedekind_number_field_of_witt_homogeneity (k : WittHomogeneityHypotheses) : matrix_bound_dedekind_number_field_condition := model_lifting_principles_1.mab_100 k

end w_arith.AbelianHeights_1.RelativeForm_1
