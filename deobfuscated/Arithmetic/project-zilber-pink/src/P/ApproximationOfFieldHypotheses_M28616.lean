import P.PolynomialMeasureOfEstimate_M54550
import P.ExistsUniformFrobeniusLift_M12043
import P.PairingConditionOfAbsDetLe_M28660
import P.TrdegOfIndependentCoordinatePolynomial_M82224
import P.IsIntegralOfPrimeLocalTests_M43772
import P.CoordinateDerivativeOfSimpleRoot_M97527
import P.NormKroneckerEqMul_M36805
import P.AnalyticGrowthOfLocalBounds_M34535
import P.ExistsAnalyticInverseAdd_M87768
import P.ExistsCommonExceptionalInteger_M23884
import P.RationalBoxApproximation_M76650
import P.CountableFieldGrowthEstimate_M70321
import P.RingConditionOfValuation_M54285
import P.ExistsRingMapsWithNilpotentImages_M36824
import P.ExistsFiniteFiberOffExceptionalSet_M78628
import P.ProjectiveGeneratorsTrdegBound_M79307
import P.FrameReciprocalIdentity_M36477
import P.ExistsLevelCompatibleMap_M32861
import P.ExistsNsmulMemLatticeSpan_M95376
import P.SubspaceDivisorData_M90134
import P.WeightPairingOfTwistedConjugacy_M68252
import P.ExistsPrimeLeOfDerivativeDetNotMem_M75564
import P.ExistsColumnChoiceForDetProduct_M34035
import P.CurvePointVanishingOfFiberHypotheses_M98065
import P.ScaledMulMemFiltration_M46424
import P.LocalNumberFieldEstimate_M87888
import P.PolynomialReductionOfFiniteCount_M88214
import P.AffineLieMorphismOfTorsionFixed_M93019
import P.PrimeDegreeBoundsMapCastIntMatrix_M77548
import P.IsIntegralOfPrimeLocalTests_M01271
import P.IsIntegralOfPrimeLocalTests_M33946
import P.ExistsAdjoinGeneratorSmulSq_M33100
import P.ExistsUniqueAdicVariableLift_M85289
import P.IterateTwoPowLeAck_M23035
import P.ExistsComplementaryRankMinor_M08780
import P.HomogeneousIffEvalSmul_M06030

set_option autoImplicit false
namespace finite_scale_index.extended_lie_algebra

theorem approximation_of_field_hypotheses (fn : galois_level_hom_compatibility) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (isi_100 : H.matrix_descent_1) (exists_rational_intertwiner_of_weight_vanishing : integer_exponent_data.analytic_differential_condition_101) (vb : valuation_matrix_subring.fiber_reduction_term) (ex : matrix_coordinate_polynomial.valuation_polynomial_estimate_7) (inj : IntegralValuations.ratio_data_of_finite_fiber_images) (admissible_weight_of_valuation : admissible_weight.polynomial_valuation_condition_12)
    (inertia_action_of_finite_order : admissible_weight.valuative_polynomial_condition) (star : admissible_weight.binary_polynomial_valuation_condition) (exists_integral_commutator_expansion : admissible_weight.polynomial_valuation_principle_2) (exists_common_period_mod_ideal : admissible_weight.kernel_vector_polynomial_valuation_condition_1) (integral_field_realization_norm_of_coords : IntegralValuations.weighted_residue_transform) (valuation_bound_of_integrality : ValuationLinearAlgebra.mv_polynomial_valuation_criterion) (trace_mul_nilpotent_eq_zero : ValuationLinearAlgebra.parametrization_local_field_condition) (partial_derivative_relations : ValuationLinearAlgebra.repeated_block_matrix)
    (analytic_integral_condition_holds : integer_exponent_data.analytic_integral_condition_1) (S : DerivationEmbeddingInvariance) (all : integral_matrix_polynomial_bound.even_theta_integrality S) : scaled_measure_family.even_theta_parameter_criterion S := by
  have := R.aev_100; have := R.etale_reduction_of_etale_coordinates; have := R.integral_ring_principle; have := R.tendsto_of_completion_fixed; have := R.power_series_map_of_derivations; have := R.push; have := R.flat_bound_of_surjective_tests; have := R.smo_100
  have := R.local_orbit_comparison; have := R.submodule_family_closed; have := R.exists_uniform_frobenius_lift; have := R.polynomial_measure_of_estimate ex; have := padic_operator_condition.exists_approx_of_decomposition_invariant; have := TensorHeightBounds.valuation_derivative_condition_holds; have := LocalIntegralityTests.valuation_differential_condition_holds; have := DifferentiableMap.projective_point_condition_mono
  have := valuation_matrix_subring.P.continuous_symplectic_family_aux; have := valuation_matrix_subring.P.analytic_differential_condition_holds_8; have := valuation_matrix_subring.P.int; have := residue_matrix_finset_property; have local_congruence_of_intertwining := eventually_analytic_orbit_relation fn; have := field_range_le_of_ratios_generate
  have : multivariate_polynomial_condition_14 := norm_kronecker_eq_mul (van_200 ‹_› ‹_›) ‹_› ‹_›
  have : independent_multiples_small_span_bound := by apply dedekind_integrality_condition_5.derivation_frame_base_change; assumption
  have : finite_place_condition_6 := by apply dedekind_integrality_condition_5.commute_conj_iff <;> assumption
  have : exists_chart_with_integral_ratios := by apply IntegralCoordinates_1.polynomial_expression_le_exp_bound <;> assumption
  have : number_field_local_estimate := by apply box_residue.ring_condition_of_valuation <;> assumption
  have : smooth_continuity_condition_3 := by apply box_residue.differentiability_of_modular_condition <;> assumption
  have : analytic_continuation_hypothesis_1 := by apply box_residue.exi_113 <;> assumption
  have : arithmetic_valuation_condition_2 := by apply box_residue.field_ring_property_of_local_comparison <;> assumption
  have : valuation_height_condition_6 := by apply differential_field_condition_11.is_adic_complete_of_cauchy_limits <;> assumption
  have : valuation_product_condition_3 := by apply differential_field_condition_11.exists_level_compatible_map <;> assumption
  have : paired_representation_bounds_empty := by apply differential_field_condition_11.exists_nsmul_mem_lattice_span <;> assumption
  exact pro_100 S (spanning_family_vanishing_criterion.admissible_weight_valuation_bound_1 admissible_weight_of_valuation inertia_action_of_finite_order star exists_integral_commutator_expansion exists_common_period_mod_ideal integral_field_realization_norm_of_coords valuation_bound_of_integrality trace_mul_nilpotent_eq_zero partial_derivative_relations (exists_common_exceptional_integer tendsto_padic_of_pow_dvd_sub) log_product_ratio_le_matrix_bound.polynomial_bound_of_canonical_heights log_product_ratio_le_matrix_bound.determinant_equations_of_local_bounds (exists_adjoin_generator_smul_sq log_product_ratio_le_matrix_bound.determinant_equations_of_local_bounds local_congruence_of_intertwining isi_100 exists_rational_intertwiner_of_weight_vanishing) log_product_ratio_le_matrix_bound.le_sub_inv_mul_of_margin (valuation_matrix_subring.differential_independence_3.iterate_two_pow_le_ack vb valuation_matrix_subring.intermediate_polynomial) analytic_integral_condition_holds S all)
    (by apply dedekind_integrality_condition_5.analytic_matrix_criterion_1 <;> assumption) (by apply uniformized_torsion_subgroup.box_divisibility_of_separation <;> assumption) (by apply uniformized_torsion_subgroup.is_term_grouped_coefficients <;> assumption) (by apply uniformized_torsion_subgroup.curve_point_vanishing_of_fiber_hypotheses <;> assumption)
    (by apply PrimeIdealEstimates.integer_ring_criterion_of_saturation <;> assumption) (by apply differential_field_condition_11.curve_point_bound_of_auxiliary_bounds <;> assumption) (by apply IntegralCoordinates_1.valuation_extension_of_approximation <;> assumption) (by apply uniformized_torsion_subgroup.polynomial_reduction_of_finite_count <;> assumption)
    (by apply AnalyticCoordinates_3.polynomial_criterion_of_valuation_bounds <;> assumption) (by apply PrimeIdealEstimates.polynomial_elimination_of_local_criteria <;> assumption) inj

end finite_scale_index.extended_lie_algebra
