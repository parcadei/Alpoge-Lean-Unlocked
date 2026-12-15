import P.ExistsFiniteValuationNeighborhood_M74107
import P.PolynomialSumRangeBound_M24627
import P.NormSqMulPowLeSumOfSquares_M17573
import P.ExistsBoundedProjectiveScaling_M23646
import P.MemOfCoordinateExtension_M41291
import P.ExistsAlgEquivOfFixedValues_M51786
import P.ScaledMulMemFiltration_M84421
import P.WeightPairingOfTwistedConjugacy_M49850
import P.TrdegOfIndependentCoordinatePolynomial_M26805
import P.DifferentialMembershipIff_M77194
import P.TrdegOfIndependentCoordinatePolynomial_M02647
import P.FgOfAdjoinRatiosEqTop_M48429
import P.PolynomialExpressionBoundMapOfMonomial_M56651
import P.EventuallyTransferToAlgClosedFields_M47643
import P.MatrixComparisonOfLocalData_M21874
import P.PrimeQuotientSubstitutionRelations_M82318
import P.ExistsMonicDivisionDegreeBound_M94957
import P.EvalWeightedHomogeneousScale_M87612
import P.Cont_MvPoly_M54530
import P.ExistsMultipleOfEigenvalueMem_M68616
import P.ArithmeticPolynomialConditionHolds_M99300
import P.ExistsMonicDivisionDegreeBound_M55298
import P.ExistsNonzeroMinorAndLargerVanish_M24906
import P.IsIntegralOfPrimeLocalTests_M60041
import P.IndexedSubstitutionOfAnalyticData_M64838
import P.ExistsResidueSpecialization_M84293
import P.EventuallyTransferToAlgClosedFields_M08131
import P.ExistsIntegralAdjointSeparator_M23222
import P.MatrixBoundsOfEntrywiseApprox_M46795
import P.ExistsRingMapsWithNilpotentImages_M59891
import P.FieldRangeLeOfRatiosGenerate_M35278
import P.CommutingSpanInvolutionBound_M38798
import P.FactorialMemPrimeOfLogNormBound_M72858
import P.MatrixBoundsOfEntrywiseApprox_M29623
import P.ExistsPrimeLeOfDerivativeDetNotMem_M24017
import P.MapBlockMatrix_M87131
import P.DefinableFormulaBlockMatrixData_M93479
set_option autoImplicit false
namespace finite_scale_index.analytic_matrix_data

theorem height_comparison_of_matrix_bounds (_ : SiegelGeometry.F.zilber_pink_height_bound_13) (_ : SiegelGeometry.F.complex_automorphism_orbit_laws) (_ : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (_ : SiegelGeometry.F.coordinate_field) (_ : SiegelGeometry.coordinate_degree_condition) (_ : SiegelGeometry.TypeARootRelations) (_ : SiegelGeometry.obs_100) (_ : Lie.bounded_convex_lie_chart_laws) (_ : Lie.matrix_extension_property)
    (_ : N.analytic_matrix_condition_17) (_ : N.zilber_pink_height_bound_13) (_ : N.theta_locus_cardinality_criterion) (_ : F.CanonicalHeights_1) (_ : F.lie_trace_nondegeneracy) (_ : F.lie_normalizer_reduction_2) (_ : F.polynomial_continuity_condition_4) (_ : F.card_common_zeros_le_of_not_dvd) (_ : F.mv_polynomial_elimination_property) (_ : analytic_on_complex_ball.smooth_continuity_condition_2) (_ : analytic_on_complex_ball.analytic_matrix_hypothesis)
    (_ : analytic_on_complex_ball.eventually_exists_automorphic_matrix) (_ : analytic_on_complex_ball.complex_intermediate_field_bound.exists_homogeneous_polynomial_presentation) (_ : holds_after_finite_extension.differential_continuity_condition_36) (_ : holds_after_finite_extension.uniform_valuative_condition) (_ : RationalBoxApproximation.paired_indices_of_signed_level_realization) (_ : RationalBoxApproximation.analytic_differential_condition_15) (_ : RationalBoxApproximation.analytic_derivation_condition_2) (_ : valuation_reduction_principle) (_ : absolute_value_hypothesis) (_ : local_approximation_bound)
    (_ : alg_of_size_of_invariant_siegel_quot) : monic_division_continuity_condition ∧ exists_compatible_graded_theta_family := by
  have : differential_span_height_comparison := by apply finite_scale_index.analytic_matrix_data.IntegralPolynomial_3.pow <;> assumption
  have : local_fiber_equivalence_mod_three := by apply finite_scale_index.analytic_matrix_data.PolynomialShifts.mab_100 <;> assumption
  have : series_evaluation_algebra := by apply finite_scale_index.analytic_matrix_data.PolynomialIndexWitnesses.polynomial_sum_range_bound <;> assumption
  have : conjugate_germs_of_intertwining_derivative := by apply finite_scale_index.analytic_matrix_data.AnalyticDerivatives_3.analytic_period_condition_holds <;> assumption
  have : valuation_tuple_number_field_condition := by apply finite_scale_index.analytic_matrix_data.PrimeToLevelData.exists_exponential_summability <;> assumption
  have : monic_division_continuity_condition := by apply finite_scale_index.analytic_matrix_data.Ab.exists_cone_coordinates_1 <;> assumption
  have : analytic_differentiability_condition_5 := by apply finite_scale_index.analytic_matrix_data.Ab.det_pow_mul_prod_det_eq <;> assumption
  have : arithmetic_dedekind_domain_condition := by apply finite_scale_index.analytic_matrix_data.AnalyticContinuity_5.complex_differentiable_iff_antilinear_zero <;> assumption
  have : theta_relations_field_condition := by apply finite_scale_index.analytic_matrix_data.AnalyticContinuity_5.complex_of_rooted_direction_system <;> assumption
  have : analytic_continuity_condition_9 := by apply finite_scale_index.analytic_matrix_data.AnalyticContinuity_5.analytic_continuity_of_polynomial_complexity <;> assumption
  have : idempotent_component_hom := by apply finite_scale_index.analytic_matrix_data.MatrixNorms.f670928 <;> assumption
  have : analytic_continuity_condition_6 := by apply finite_scale_index.analytic_matrix_data.MatrixNorms.real_matrix_estimate_1 <;> assumption
  have : valuation_extension_hypothesis_5 := by apply finite_scale_index.analytic_matrix_data.AnalyticFieldExtensions_3.exists_base_coordinates_of_galois_stable_line <;> assumption
  have : complex_intermediate_field_bound := by apply finite_scale_index.analytic_matrix_data.ResidueContinuity.fg_of_adjoin_ratios_eq_top <;> assumption
  have : orthogonal_splitting_polynomial_estimate := by apply finite_scale_index.analytic_matrix_data.ProjectiveCoordinates.analytic_estimate_of_common_zero_bound <;> assumption
  have : adjoint_dilate_cover := by apply finite_scale_index.analytic_matrix_data.MatrixTopology.analytic_condition_of_polynomial_estimate_1 <;> assumption
  have : analytic_polynomial_hypothesis_8 := by apply finite_scale_index.analytic_matrix_data.MatrixTopology.analytic_matrix_of_smooth_continuity <;> assumption
  have : MatrixNorms_1.compact_domain_coordinate_bound := by apply finite_scale_index.analytic_matrix_data.MatrixNorms_1.norm_sq_mul_pow_le_sum_of_squares <;> assumption
  have : graded_fraction_analytic_extension_condition := by apply finite_scale_index.analytic_matrix_data.MatrixNorms_1.commute_local_parameter_pow <;> assumption
  have : etale_solution_power_invariance := by apply finite_scale_index.analytic_matrix_data.K.function_algebra_obstruction <;> assumption
  have : valuative_matrix_condition_2 := by apply finite_scale_index.analytic_matrix_data.S.exists_bounded_rational_witness <;> assumption
  have : indexed_substitution_condition := by apply finite_scale_index.analytic_matrix_data.S.indexed_substitution_of_analytic_data <;> assumption
  have : admissible_growth := by apply finite_scale_index.analytic_matrix_data.PrimeToLevelData.admissible_growth_of_jacobian <;> assumption
  have : ComplexMatrixHypotheses := by apply finite_scale_index.analytic_matrix_data.AnalyticMatrixContinuity.projection_inverse_identities <;> assumption
  have : local_coordinate_bound_of_large_subset := by apply finite_scale_index.analytic_matrix_data.S.eventually_mem_span_over_subring <;> assumption
  have : differential_measure_bound_by_function := by apply finite_scale_index.analytic_matrix_data.S.weight_pairing_of_twisted_conjugacy <;> assumption
  have : siegel_family_polynomial_condition := by apply finite_scale_index.analytic_matrix_data.Ab.finite_matrix_of_differential_bound <;> assumption
  have : compatible_etale_solutions_in_towers := by apply finite_scale_index.analytic_matrix_data.Ab.exists_bivariate_lift_of_coeff_mem <;> assumption
  have : analytic_continuation_hypothesis := by apply finite_scale_index.analytic_matrix_data.S.lam <;> assumption
  have : locally_uniform_convergence_of_uniform_on_nhd := by apply finite_scale_index.analytic_matrix_data.HolomorphicBallBounds.uniform_limit_local_bound <;> assumption
  have : analytic_polynomial_extension_property_1 := by apply finite_scale_index.analytic_matrix_data.HolomorphicBallBounds.exists_invertible_matrix_of_embeddings <;> assumption
  have : arithmetic_polynomial_condition_91 := by apply finite_scale_index.analytic_matrix_data.TraceBaseChange.arithmetic_polynomial_condition_holds <;> assumption
  have : fixed_point_of_field_action_compatibility := by apply finite_scale_index.analytic_matrix_data.PolynomialMatrixEvaluation_1.canonical_height_estimate_of_hypotheses <;> assumption
  have : eventual_transformed_matrix_identity := by apply finite_scale_index.analytic_matrix_data.MatrixIdeal_1.arg <;> assumption
  have : hypersurface_action_compatibility := by apply finite_scale_index.analytic_matrix_data.ContinuousAnalyticMaps.height_bound_of_valuation_bounds <;> assumption
  have : analytic_substitution_condition_2 := by apply finite_scale_index.analytic_matrix_data.ComplexMatrixNorms.germ_rigidity_of_local_constancy <;> assumption
  have : global_etale_solution_extension := by apply finite_scale_index.analytic_matrix_data.MatrixEvaluation.definable_exists_bounded_degree <;> assumption
  have : analytic_polynomial_growth_condition_1 := by apply finite_scale_index.analytic_matrix_data.MatrixEvaluation.analytic_matrix_criterion <;> assumption
  have : matrix_descent_1 := by apply finite_scale_index.analytic_matrix_data.K.isi_100 <;> assumption
  have : eventually_exists_paired_representation_at_point := by apply finite_scale_index.analytic_matrix_data.PolynomialExpansion_8.analytic_condition_of_polynomial_estimate <;> assumption
  have : even_theta_relations_condition_5 := by apply finite_scale_index.analytic_matrix_data.IntermediateFieldIntegrality_5.rel_index_bound_and_finite_cover <;> assumption
  have : analytic_polynomial_extension_condition_3 := by apply finite_scale_index.analytic_matrix_data.PolynomialExpansion_8.algebraicity_of_galois_estimate <;> assumption
  have : local_valuation_hypothesis_2 := by apply finite_scale_index.analytic_matrix_data.LocalSubgroupData.analytic_matrix_criterion_1 <;> assumption
  have : valuation_condition_1 := by apply finite_scale_index.analytic_matrix_data.LocalSubgroupData.valuation_condition_of_analytic_hypotheses <;> assumption
  have : extended_lie_algebra := by apply finite_scale_index.analytic_matrix_data.ResidueMatrices.extended_lie_algebra_of_continuity <;> assumption
  exact ⟨‹_›, by apply PolynomialMatrixReduction.local_valuation_matrix_reduction <;> assumption⟩

theorem analytic_projection_coordinate_bound (h : monic_division_continuity_condition ∧ exists_compatible_graded_theta_family) : splitting_analytic_polynomial_bound ∧ Nonempty DerivationEmbeddingInvariance :=
  ⟨PolynomialMatrixReduction.iff_exists_bounded_block_data h.1 h.2, ⟨⟨fun D => (PolynomialMatrixReduction.iff_exists_bounded_block_data h.1 h.2 D).some⟩⟩⟩

end finite_scale_index.analytic_matrix_data
