import P.BaseOfValuationConditions_M50873
import P.ContinuousPolynomialEval_M92872
import P.ExistsQuarticDuplicationMatrix_M42137
import P.LocalAnalyticSublevelBound_M77440
import P.ObjectConditionHolds_M35035
import P.SiegelPolynomialBound_M35113
import P.PolynomialConditionOfElimination_M96836
import P.PolynomialEliminationOfDifferentiabili_M46934
import P.SiegelZilberPinkHeightBound_M91952
import P.ExistsPolynomialOverSubfield_M31530
import P.FinCastInjective_M15430
import P.EvalSmulOfHomogeneousTernary_M63596
import P.ExistsSiegelCombinationMatrix_M45261
import P.ClosedSubsetCone_M43028
import P.ComplexBinaryMatrixOfSymplecticShift_M41482
import P.ScaledCorrectionsMemValuationSubringHo_M58798
import P.EvalSmulOfHomogeneousTernary_M77357
import P.MatrixActionMemOfMapsLe_M05067
import P.SpecialLocusHeightBound_M36621
import P.ExistsAuxiliaryPolynomialDegreeBound_M86458
import P.FiniteRelationWitnesses_M97051
import P.FgAdjoinAndIsTranscendenceBasis_M94744
import P.ExistsAdjointOrbitApproximation_M73679
import P.ExistsColumnChoiceForDetProduct_M84839
import P.ClosedProjectiveEmbedding_M58430
import P.MatrixLatticeOfCoprimeLevel_M87746
import P.ExistsHermitianQuadraticPotential_M66465
import P.AdditionFormulaDerivatives_M78169
import P.AevalPderivPolynomialAeval_M59550
import P.ExistsUniformTraceBound_M45529
import P.LieExtensionCompatibility_M74168
import P.HypersurfaceBoundOfJacobian_M20895
import P.LocalOrbitComparison_M26824
import P.TransferDefinableIffFromDistinguishedM_M04895
import P.AdditionFormulaDerivatives_M27141
import P.FderivBlockComponent_M39007
import P.HasDerivAtChartAffineLine_M38423
import P.ExistsCongruentLiftOfSmallCoordinates_M03568
import P.PairingConditionOfAbsDetLe_M58197
import P.HasDerivAtDeformation_M45621
import P.SelfAdjointLieProjection_M48844
import P.TransferInvariantValuationPredicate_M90072
import P.ValuationBoundOfDerivationStability_M81363
import P.EqOfBottomSequence_M29069
import P.FiniteScaleHypotheses_M49161
import P.LieNormBound_M15518
import P.NormalizerReductionOfContinuity_M06093
import P.ExistsLieStabilizer_M26967
import P.HomIntertwinesAd_M13423
import P.PairingRadicalEqZero_M95035
import P.OneMatrixAction_M12715
import P.LieMatrixDescent_M25368
import P.FieldRangeLeOfRatiosGenerate_M41910
import P.NormSqMulPowLeSumOfSquares_M88104
import P.AnalyticBallFilterCondition_M42457
import P.PairedRepresentationBounds_M16370
import P.MatrixReductionOfHeightBounds_M23114

set_option autoImplicit false
namespace PairedHypotheses

structure PairedCoreHypotheses : Prop where

theorem exists_symplectic_shift_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.F.exists_symplectic_action_with_shift :=
  SiegelGeometry.F.exists_symplectic_action_with_shift_holds
theorem siegel_zilber_pink_height_bound (o : PairedCoreHypotheses) : SiegelGeometry.F.zilber_pink_height_bound_8 :=
  SiegelGeometry.F.zilber_pink_bound_of_symplectic_shift (exists_symplectic_shift_of_paired_core o)
theorem siegel_field_condition_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.F.special_locus_height_condition :=
  SiegelGeometry.F.special_locus_height_bound
theorem complex_norm_condition_of_paired_core (o : PairedCoreHypotheses) : SiegelGeometry.F.coordinate_field :=
  SiegelGeometry.F.coordinate_field_of_extension_hypotheses (siegel_field_condition_of_core o)
theorem finite_field_condition_of_paired_core_2 (_o : PairedCoreHypotheses) : SiegelGeometry.F.projective_image_homogenization_principle :=
  SiegelGeometry.F.zilber_pink_height_bound_holds_1
theorem siegel_finiteness_of_paired_core (o : PairedCoreHypotheses) : SiegelGeometry.F.zilber_pink_height_conjecture :=
  SiegelGeometry.F.zilber_pink_of_coordinate_field_and_height (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o)
theorem scaled_corrections_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.F.scaled_corrections_mem_valuation_subring :=
  SiegelGeometry.F.scaled_corrections_mem_valuation_subring_holds
theorem siegel_condition_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.F.zilber_pink_height_bound_13 :=
  SiegelGeometry.F.siegel_zilber_pink_height_bound_1
theorem zilber_pink_height_bound_of_paired_core (o : PairedCoreHypotheses) : SiegelGeometry.F.frame_zilber_pink_height_bound :=
  SiegelGeometry.F.zilber_pink_height_bound_reduction (siegel_condition_of_paired_core o)
theorem binary_polynomial_of_paired_core (o : PairedCoreHypotheses) : SiegelGeometry.F.BinaryPolynomial_1 :=
  SiegelGeometry.F.binary_polynomial_of_height_bound (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o) (siegel_finiteness_of_paired_core o) (scaled_corrections_of_paired_core o) (zilber_pink_height_bound_of_paired_core o)
theorem lie_norm_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.Lie.bounded_convex_lie_chart_laws :=
  finite_scale_index.L.lie_norm_bound
theorem canonical_heights_of_paired_core_1 (_o : PairedCoreHypotheses) : finite_scale_index.F.CanonicalHeights_1 :=
  finite_scale_index.L.canonical_heights
theorem lie_data_of_core (_o : PairedCoreHypotheses) : finite_scale_index.Lie.matrix_extension_property :=
  finite_scale_index.L.lie_matrix_norm_bound
theorem analytic_matrix_condition_of_paired_core_2 (_o : PairedCoreHypotheses) : finite_scale_index.N.analytic_matrix_condition_17 :=
  finite_scale_index.L.hypersurface_analytic_matrix_condition
theorem polynomial_continuity_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.F.polynomial_continuity_condition_17 :=
  finite_scale_index.L.polynomial_continuity_of_lie_extension (lie_norm_of_paired_core o) (lie_data_of_core o) (analytic_matrix_condition_of_paired_core_2 o)
theorem module_condition_of_paired_core_1 (_o : PairedCoreHypotheses) : finite_scale_index.F.continuous_polynomial_condition_36 :=
  finite_scale_index.L.group_module_condition_2
theorem analytic_derivative_on_rational_box (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.prime_field_condition_of_lie_extension :=
  finite_scale_index.RationalBoxApproximation.canonical_height_criterion
theorem box_approximation_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.weighted_irreducibility_automorphism_condition :=
  analytic_derivative_on_rational_box o (lie_norm_of_paired_core o) (lie_data_of_core o)
theorem continuous_differential_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.differential_continuity_of_continuation :=
  finite_scale_index.RationalBoxApproximation.analytic_condition_of_graded_generators
theorem box_approximation_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.differential_continuity_condition_36 :=
  continuous_differential_of_paired_core o (lie_norm_of_paired_core o) (lie_data_of_core o) (box_approximation_of_paired_core_1 o)
theorem analytic_derivative_of_box_approximation (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_regularity_condition_10 :=
  finite_scale_index.RationalBoxApproximation.exists_common_coordinate_indexing
theorem paired_core_implies_box_condition (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.paired_indices_of_signed_level_realization :=
  analytic_derivative_of_box_approximation o (canonical_heights_of_paired_core_1 o)
theorem differentiable_of_box_analytic (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_differential_of_prime_field_condition :=
  finite_scale_index.RationalBoxApproximation.analytic_derivative_condition_holds_2
theorem approximation_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_differential_condition_7 :=
  differentiable_of_box_analytic o (box_approximation_of_paired_core_1 o) (box_approximation_of_paired_core o)
theorem analytic_box_derivative (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_derivative_condition_26 :=
  finite_scale_index.RationalBoxApproximation.closed_or_finite_span_obstruction
theorem box_differentiability_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.finite_fiber_closure_of_canonical_heights :=
  finite_scale_index.RationalBoxApproximation.exists_exponential_counting_parameters
theorem finite_scale_index_property (_o : PairedCoreHypotheses) : finite_scale_index.N.zilber_pink_height_bound_13 :=
  finite_scale_index.L.zilber_pink_height_bound_holds_2
theorem core_dehomogenization_coeff (_o : PairedCoreHypotheses) : finite_scale_index.Lie.dehomogenization_coeff_spec_1 :=
  finite_scale_index.L.dehomogenization_coefficient_spec
theorem lie_matrix_descent_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.Lie.matrix_descent_1 :=
  finite_scale_index.L.lie_matrix_descent
theorem analytic_ball_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.smooth_continuity_condition_2 :=
  finite_scale_index.analytic_on_complex_ball.P.exists_bounded_additive_pairing_cone (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (lie_norm_of_paired_core o) (lie_data_of_core o) (core_dehomogenization_coeff o) (lie_matrix_descent_of_paired_core o)
theorem finite_fiber_closure_of_paired (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.finite_fiber_closure :=
  box_differentiability_of_paired_core o (canonical_heights_of_paired_core_1 o) (analytic_ball_condition_of_paired_core o) (box_approximation_of_paired_core_1 o)
theorem box_approximation_of_paired (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_differential_condition_15 :=
  analytic_box_derivative o (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core o) (approximation_of_paired_core o) (finite_fiber_closure_of_paired o)
theorem rational_box_differential (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.dehomogenization_spec_of_canonical_heights :=
  finite_scale_index.RationalBoxApproximation.exists_homogeneous_of_bounded_polynomial
theorem dehomogenization_coeff_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.dehomogenization_coeff_spec_1 :=
  rational_box_differential o (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (approximation_of_paired_core o)
theorem analytic_box_differentiability (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.valuative_condition_of_period_tuple :=
  finite_scale_index.RationalBoxApproximation.exists_nonzero_specialization_factor
theorem lie_trace_nondegenerate_of_core (o : PairedCoreHypotheses) : finite_scale_index.F.lie_trace_nondegeneracy :=
  finite_scale_index.L.lie_trace_nondegeneracy_of_extension (lie_norm_of_paired_core o) (lie_data_of_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o)
theorem box_derivative_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.period_tuple_condition_of_height_data :=
  finite_scale_index.RationalBoxApproximation.estimate_of_single_depth_weight
theorem continuity_of_paired_core_2 (_o : PairedCoreHypotheses) : SiegelGeometry.height_bound_of_continuous_action :=
  SiegelGeometry.SchemeSetting_1.differential_regularity_holds
theorem siegel_differential_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.continuous_action_condition :=
  SiegelGeometry.continuous_action_condition_holds
theorem siegel_differential_condition_of_core (o : PairedCoreHypotheses) : SiegelGeometry.zilber_pink_height_bound_1 :=
  continuity_of_paired_core_2 o (siegel_differential_of_core o)
theorem paired_coordinate_locus_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.paired_coordinate_locus_1 :=
  SiegelGeometry.paired_coordinate_locus_2
theorem siegel_field_property_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.obs_100 :=
  SiegelGeometry.arithmetic_polynomial_estimate
theorem differential_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.unlikely_intersection_height_bound :=
  finite_scale_index.R.height_bound_of_arithmetic_bound (siegel_field_property_of_paired_core o)
theorem polynomial_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.multivariate_polynomial_hypothesis_2 :=
  finite_scale_index.local_approximation_bound.find (differential_condition_of_paired_core o)
theorem polynomial_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.multivariate_polynomial_data_condition :=
  finite_scale_index.local_approximation_bound.valuation_derivation_basis_criterion (paired_coordinate_locus_of_core o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (polynomial_of_paired_core o)
theorem paired_core_implies_field_condition (o : PairedCoreHypotheses) : finite_scale_index.F.mv_polynomial_elimination_property :=
  finite_scale_index.local_approximation_bound.polynomial_elimination_of_continuity (canonical_heights_of_paired_core_1 o) (polynomial_continuity_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (box_approximation_of_paired_core o) (polynomial_condition_of_paired_core o)
theorem analytic_differential_of_box_approximation (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_extension_of_lie_trace :=
  finite_scale_index.RationalBoxApproximation.analytic_extension_of_tangent_constraints
theorem box_metric_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.exists_local_differentiable_parametrization :=
  analytic_differential_of_box_approximation o (lie_norm_of_paired_core o) (lie_data_of_core o) (lie_trace_nondegenerate_of_core o) (box_approximation_of_paired_core_1 o) (box_approximation_of_paired_core o)
theorem continuous_subfield_map_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.field_continuity_condition :=
  finite_scale_index.RationalBoxApproximation.exists_column_choice_for_det_product
theorem box_continuity_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.signed_level_compact_cover_criterion :=
  continuous_subfield_map_of_paired_core o (box_approximation_of_paired_core o)
theorem differential_analytic_on_box (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_inverse_condition_1 :=
  finite_scale_index.RationalBoxApproximation.finite_evaluation_comparison
theorem object_condition_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.object_condition :=
  SiegelGeometry.object_condition_holds
theorem analytic_polynomial_on_ball (_o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_polynomial_extension_2 :=
  finite_scale_index.analytic_on_complex_ball.Y.analytic_polynomial_extension_holds
theorem admissible_form_derivative_criterion (_o : PairedCoreHypotheses) : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_criterion :=
  is_admissible_matrix.holds_for_admissible_forms.Q.cont_diff_at_transition
theorem finite_extension_differential_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_continuity_condition_36 :=
  finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5.analytic_condition_of_graded_generators (lie_norm_of_paired_core o) (lie_data_of_core o) (admissible_form_derivative_criterion o)
theorem analytic_matrix_condition_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_matrix_hypothesis :=
  finite_scale_index.analytic_on_complex_ball.P.analytic_matrix_of_canonical_heights (analytic_ball_condition_of_paired_core o) (finite_extension_differential_of_paired_core o) (canonical_heights_of_paired_core_1 o)
theorem closed_embedding_of_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.ClosedProjectiveEmbedding :=
  finite_scale_index.analytic_on_complex_ball.P.closed_projective_embedding (analytic_ball_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (lie_norm_of_paired_core o) (finite_extension_differential_of_paired_core o) (canonical_heights_of_paired_core_1 o)
theorem polynomial_analyticity_of_paired_core_1 (_o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_polynomial_growth :=
  finite_scale_index.analytic_on_complex_ball.Y.analytic_polynomial_control
theorem valuation_reduction_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.valuation_reduction_principle :=
  SiegelGeometry.SchemeSetting_1.valuation_reduction_principle_holds_1
theorem nondegenerate_matrix_conditions_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.nondegenerate_matrix_conditions :=
  SiegelGeometry.nondegenerate_matrix_conditions_hold
theorem type_a_root_relations_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.TypeARootRelations :=
  SiegelGeometry.type_a_root_relations_1
theorem valuation_reduction_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.valuation_reduction_principle :=
  finite_scale_index.R.matrix_reduction_of_height_bounds (valuation_reduction_of_paired_core o) (nondegenerate_matrix_conditions_of_core o) (type_a_root_relations_of_paired_core o) (siegel_field_property_of_paired_core o)
theorem continuous_measure_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.N.continuous_measure_condition_2 :=
  finite_scale_index.N.AnalyticDerivative_5.mem_of_iterate_smul_relation
theorem number_field_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.N.theta_locus_cardinality_criterion :=
  continuous_measure_of_paired_core o (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o)
theorem finite_ball_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_matrix_condition :=
  finite_scale_index.N.ContinuousMatrices.finite_index_bound_of_height_count (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (number_field_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o)
theorem analytic_matrix_on_ball (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_matrix_condition_2 :=
  finite_scale_index.analytic_on_complex_ball.P.analytic_matrix_of_continuity (analytic_ball_condition_of_paired_core o) (finite_extension_differential_of_paired_core o)
theorem analytic_estimate_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.finite_family_type :=
  finite_scale_index.analytic_on_complex_ball.Y.matrix_lattice_of_coprime_level (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (number_field_of_paired_core_1 o) (analytic_ball_condition_of_paired_core o)
theorem analytic_matrix_condition_of_paired_core_3 (_o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.period_uniformization_near_ultrafilter_limit :=
  finite_scale_index.N.monodromy_comparison_condition.analytic_ball_filter_condition
theorem finite_set_condition_on_ball (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_matrix_criterion_2 :=
  finite_scale_index.analytic_on_complex_ball.G.exists_adjoint_orbit_approximation_1 (lie_norm_of_paired_core o) (lie_data_of_core o) (finite_scale_index_property o) (analytic_ball_condition_of_paired_core o)
theorem analytic_matrix_of_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.linear_relations_analytic_matrix_condition :=
  finite_scale_index.analytic_on_complex_ball.B.polynomial_differentiation_bound (lie_norm_of_paired_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (canonical_heights_of_paired_core_1 o) (analytic_ball_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_1 o) (analytic_matrix_on_ball o) (analytic_estimate_of_paired_core_1 o) (analytic_matrix_condition_of_paired_core_3 o) (finite_ball_of_paired_core o) (finite_set_condition_on_ball o)
theorem analytic_polynomial_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_multivariate_polynomial_condition :=
  polynomial_analyticity_of_paired_core_1 o (valuation_reduction_of_paired_core_1 o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (number_field_of_paired_core_1 o) (finite_ball_of_paired_core o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (polynomial_condition_of_paired_core o) (analytic_ball_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_1 o) (analytic_matrix_of_core o) (analytic_estimate_of_paired_core_1 o)
theorem local_sublevel_bound_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.local_analytic_sublevel_bound_1 :=
  SiegelGeometry.local_analytic_sublevel_bound
theorem core_analytic_condition (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.graded_system_analytic_polynomial_condition :=
  finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.modular_bound_of_sublevel_bound (local_sublevel_bound_of_core o)
theorem linear_independence_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.differentiability_continuity_condition_3 :=
  analytic_polynomial_on_ball o (lie_trace_nondegenerate_of_core o) (analytic_matrix_condition_of_paired_core_1 o) (closed_embedding_of_core o) (analytic_polynomial_of_paired_core o) (core_analytic_condition o)
theorem polynomial_family_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.F.differential_continuity_condition_14 :=
  finite_scale_index.local_approximation_bound.polynomial_condition_of_linear_independence (linear_independence_of_paired_core o)
theorem finite_field_condition_of_core_2 (o : PairedCoreHypotheses) : finite_scale_index.alg_of_size_of_invariant_siegel_quot :=
  finite_scale_index.local_approximation_bound.hypersurface_bound_of_jacobian (siegel_differential_condition_of_core o) (object_condition_of_core o) (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o) (siegel_finiteness_of_paired_core o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (paired_core_implies_field_condition o) (box_approximation_of_paired_core o) (approximation_of_paired_core o) (box_metric_of_paired_core o) (box_continuity_of_paired_core o) (polynomial_family_of_paired_core_1 o)
theorem box_differentiability_of_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_derivation_condition_2 :=
  differential_analytic_on_box o (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o) (siegel_finiteness_of_paired_core o) (lie_trace_nondegenerate_of_core o) (finite_field_condition_of_core_2 o)
theorem analytic_differentiation_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_rank_condition :=
  finite_scale_index.RationalBoxApproximation.int
theorem box_valuation_bound_of_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.intermediate_field_valuation_bound_6 :=
  analytic_differentiation_of_paired_core o (canonical_heights_of_paired_core_1 o) (approximation_of_paired_core o) (finite_fiber_closure_of_paired o)
theorem rational_box_polynomial_condition (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.analytic_differential_condition_39 :=
  finite_scale_index.RationalBoxApproximation.analytic_differential_condition_at_single_depth
theorem period_tuple_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.period_tuple_condition :=
  box_derivative_of_paired_core o (siegel_differential_condition_of_core o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (paired_core_implies_field_condition o) (paired_core_implies_box_condition o) (box_approximation_of_paired_core o) (approximation_of_paired_core o) (finite_fiber_closure_of_paired o) (box_metric_of_paired_core o) (box_continuity_of_paired_core o) (box_differentiability_of_core o) (box_valuation_bound_of_core o) (rational_box_polynomial_condition o)
theorem valuative_field_theorem (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.valuative_field_condition_2 :=
  analytic_box_differentiability o (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (finite_fiber_closure_of_paired o) (box_approximation_of_paired o) (period_tuple_of_paired_core o)
theorem box_differential_bound_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.integral_polynomial_implication_and_descent :=
  finite_scale_index.RationalBoxApproximation.optional_place_transition
theorem complex_matrix_of_core (o : PairedCoreHypotheses) : SiegelGeometry.F.complex_binary_matrix :=
  SiegelGeometry.F.complex_binary_matrix_of_symplectic_shift (exists_symplectic_shift_of_paired_core o)
theorem continuous_of_box_analytic (_o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.valuation_of_canonical_heights_and_embedding :=
  finite_scale_index.RationalBoxApproximation.homogeneous_pullback_vanishing
theorem valuation_condition_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.bounded_relation_of_valuation_cover :=
  continuous_of_box_analytic o (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired o)
theorem finite_extension_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.uniform_valuative_condition :=
  finite_scale_index.holds_after_finite_extension.AnalyticMap_3.is_integral_quotient_of_prime_tests (lie_norm_of_paired_core o) (lie_data_of_core o) (core_dehomogenization_coeff o) (admissible_form_derivative_criterion o)
theorem extension_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_regularity_3 :=
  finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1.matrix_condition_of_graded_generators (lie_norm_of_paired_core o) (lie_data_of_core o) (finite_extension_condition_of_paired_core o)
theorem filter_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.topological_filter_condition :=
  finite_scale_index.analytic_on_complex_ball.P.number_field_filter_condition (analytic_ball_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (lie_norm_of_paired_core o) (finite_extension_differential_of_paired_core o) (canonical_heights_of_paired_core_1 o)
theorem intermediate_field_condition_of_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.algebraic_specialization_condition_1 :=
  finite_scale_index.analytic_on_complex_ball.Y.uniform_points_of_prime_estimate (finite_scale_index_property o) (analytic_ball_condition_of_paired_core o)
theorem residue_continuity_of_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.Y.continuous_residue_condition :=
  finite_scale_index.analytic_on_complex_ball.Y.continuous_residue_condition_of_analytic (valuation_reduction_of_paired_core_1 o) (finite_scale_index_property o) (canonical_heights_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (polynomial_condition_of_paired_core o) (analytic_ball_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_1 o) (analytic_matrix_of_core o)
theorem filter_topology_of_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition :=
  finite_scale_index.analytic_on_complex_ball.Y.field_extension_of_differential_bounds (residue_continuity_of_core o)
theorem analytic_differential_on_ball (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_differential_condition_3 :=
  finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.differential_condition_of_modular_data (siegel_differential_condition_of_core o) (siegel_field_condition_of_core o) (object_condition_of_core o) (core_analytic_condition o)
theorem integral_polynomial_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.exists_projective_image_coordinates :=
  finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.polynomial_bound_of_lie_action (siegel_differential_condition_of_core o) (core_analytic_condition o) (analytic_differential_on_ball o)
theorem number_field_bound_of_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.exists_homogeneous_polynomial_presentation :=
  finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.analytic_differentiability_of_auxiliary_bounds (analytic_matrix_condition_of_paired_core_2 o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (finite_extension_differential_of_paired_core o) (finite_extension_condition_of_paired_core o) (extension_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_1 o) (filter_condition_of_paired_core o) (analytic_estimate_of_paired_core_1 o) (intermediate_field_condition_of_core o) (analytic_polynomial_of_paired_core o) (filter_topology_of_core o) (integral_polynomial_condition_of_paired_core o)
theorem abs_value_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.absolute_value_hypothesis :=
  finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound.exists_valuation_adapted_coordinates (number_field_bound_of_core o)
theorem box_logarithmic_bound (o : PairedCoreHypotheses) : finite_scale_index.RationalBoxApproximation.lattice_pair_integral_polynomial_condition_1 :=
  (box_differential_bound_of_paired_core o (exists_symplectic_shift_of_paired_core o) (complex_matrix_of_core o) (siegel_zilber_pink_height_bound o) (siegel_finiteness_of_paired_core o) (binary_polynomial_of_paired_core o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (module_condition_of_paired_core_1 o) (finite_field_condition_of_core_2 o) (valuation_condition_of_paired_core_1 o) (paired_core_implies_box_condition o) (approximation_of_paired_core o) (box_approximation_of_paired o) (dehomogenization_coeff_of_paired_core o) (valuative_field_theorem o)).1 (abs_value_condition_of_paired_core o)
theorem paired_core_analytic_derivative (o : PairedCoreHypotheses) : finite_scale_index.G.analytic_differentiability_condition_38 :=
  finite_scale_index.RationalBoxApproximation.differential_elimination_bound (exists_symplectic_shift_of_paired_core o) (siegel_zilber_pink_height_bound o) (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o) (siegel_finiteness_of_paired_core o) (binary_polynomial_of_paired_core o) (lie_norm_of_paired_core o) (canonical_heights_of_paired_core_1 o) (polynomial_continuity_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (box_approximation_of_paired_core o) (paired_core_implies_box_condition o) (approximation_of_paired_core o) (box_approximation_of_paired o) (dehomogenization_coeff_of_paired_core o) (valuative_field_theorem o) (fun _ => (box_logarithmic_bound o))
theorem exists_symplectic_action_with_shift_of_paired (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.exists_symplectic_action_with_shift :=
  SiegelGeometry.holds_for_admissible_forms.exists_symplectic_action_with_shift_holds
theorem siegel_polynomial_elimination_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.extension_elimination_condition :=
  SiegelGeometry.DifferentialMatrices.polynomial_elimination_of_differentiability
theorem paired_continuity_estimate (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.admissible_forms_of_analytic_hypotheses :=
  finite_scale_index.holds_after_finite_extension.analytic_continuity_of_lie_and_siegel (exists_symplectic_action_with_shift_of_paired o) (siegel_polynomial_elimination_of_paired_core o)
theorem analytic_continuity_after_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuity_of_extension_comparison :=
  finite_scale_index.holds_after_finite_extension.analytic_continuity_bound_holds
theorem admissible_polynomial_continuity_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_chart_condition :=
  SiegelGeometry.holds_for_admissible_forms.polynomial_continuity_property
theorem analytic_finiteness_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_local_inverse_criterion :=
  SiegelGeometry.holds_for_admissible_forms.analytic_differential_of_local_inverse
theorem analytic_extension_of_core_2 (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.polynomial_relation_on_analytic_image :=
  admissible_polynomial_continuity_of_core o (analytic_finiteness_of_paired_core o)
theorem admissible_analytic_eval_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_transition_condition_1 :=
  SiegelGeometry.holds_for_admissible_forms.analytic_eval_property
theorem admissible_lie_extension_compatible (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.is_compatible_lie_extension :=
  SiegelGeometry.holds_for_admissible_forms.R.lie_extension_compatible_1
theorem analytic_mv_polynomial_of_core (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_coordinates_of_polynomial_relation :=
  admissible_analytic_eval_of_core o (admissible_lie_extension_compatible o)
theorem finite_family_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_comparison_property :=
  SiegelGeometry.holds_for_admissible_forms.analytic_comparison_property_holds
theorem extension_continuity_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.exists_local_siegel_curve_relations :=
  analytic_continuity_after_extension o (exists_symplectic_action_with_shift_of_paired o) (analytic_extension_of_core_2 o) (analytic_mv_polynomial_of_core o) (finite_family_of_core o)
theorem extension_analytic_continuity (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuation_of_torsion_and_action :=
  finite_scale_index.holds_after_finite_extension.analytic_continuity_holds_1
theorem admissible_forms_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup :=
  SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup_1
theorem admissible_forms_analytic_continuity (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.symplectic_action_continuity_condition :=
  SiegelGeometry.holds_for_admissible_forms.analytic_continuity_law
theorem paired_finiteness (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.local_period_chart_of_vacuum_relations :=
  extension_analytic_continuity o (admissible_forms_of_paired_core o) (exists_symplectic_action_with_shift_of_paired o) (admissible_forms_analytic_continuity o)
theorem paired_extension_continuity (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuity_of_valuation_and_differential :=
  finite_scale_index.holds_after_finite_extension.continuity_of_analyticity
theorem dedekind_valuation_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.dedekind_valuation_condition_1 :=
  SiegelGeometry.holds_for_admissible_forms.weierstrass_dedekind_valuation_condition
theorem paired_extension_finiteness (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_section_of_local_period_chart :=
  paired_extension_continuity o (dedekind_valuation_of_paired_core o) (analytic_finiteness_of_paired_core o)
theorem arithmetic_polynomial_of_paired_core_1 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.arithmetic_polynomial_hypothesis_2 :=
  finite_scale_index.holds_after_finite_extension.arithmetic_polynomial_hypothesis_holds_3
theorem divisibility_of_box_dimension_1 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.exists_dvd_of_box_dimension :=
  finite_scale_index.holds_after_finite_extension.exists_divisor_of_box_dimension
theorem finite_extension_analytic_condition (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_extension_of_lie_comparison :=
  finite_scale_index.holds_after_finite_extension.analytic_neighborhood_condition_holds
theorem finite_extension_continuity_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_coordinate_action_laws :=
  finite_scale_index.holds_after_finite_extension.analytic_criterion
theorem differential_extension_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.automorphic_period_and_dual_lattice_laws :=
  finite_extension_analytic_condition o (finite_extension_continuity_of_paired_core o)
theorem continuity_of_paired_core_3 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_growth_of_lie_extension :=
  finite_scale_index.holds_after_finite_extension.analytic_period_property_1
theorem admissible_differential_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_continuity_bound_3 :=
  SiegelGeometry.holds_for_admissible_forms.analytic_differential_continuity
theorem dedekind_model_of_paired_core (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.dedekind_model_condition_3 :=
  admissible_differential_of_core o (admissible_lie_extension_compatible o) (admissible_forms_analytic_continuity o)
theorem finite_type_extension_condition (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_growth_condition_3 :=
  continuity_of_paired_core_3 o (admissible_lie_extension_compatible o) (exists_symplectic_action_with_shift_of_paired o) (analytic_extension_of_core_2 o) (analytic_mv_polynomial_of_core o) (dedekind_model_of_paired_core o)
theorem analytic_continuity_of_paired_data (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.local_section_continuity_condition :=
  finite_scale_index.holds_after_finite_extension.analytic_continuity_condition_holds_5
theorem admissible_continuity_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_continuity_condition_16 :=
  SiegelGeometry.holds_for_admissible_forms.analytic_continuity_condition_holds_10
theorem admissible_local_analyticity_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_domain_condition_5 :=
  SiegelGeometry.holds_for_admissible_forms.local_analytic_property
theorem siegel_valuation_ideal_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.matrix_inv_and_det_derivative_formulas :=
  SiegelGeometry.holds_for_admissible_forms.weierstrass_analytic_differential_condition
theorem analytic_polynomial_of_core (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.section_derivative_polynomial_condition :=
  admissible_local_analyticity_of_core o (dedekind_valuation_of_paired_core o) (siegel_valuation_ideal_of_core o)
theorem admissible_polynomial_map_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_map_condition_6 :=
  SiegelGeometry.holds_for_admissible_forms.analytic_polynomial_map_property
theorem admissible_analytic_polynomial_of_core_1 (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.section_analytic_polynomial_condition :=
  admissible_polynomial_map_of_core o (dedekind_valuation_of_paired_core o) (admissible_lie_extension_compatible o) (exists_symplectic_action_with_shift_of_paired o)
theorem admissible_derivative_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_restriction_condition :=
  SiegelGeometry.holds_for_admissible_forms.analytic_derivative_property
theorem admissible_constant_zero_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.constantZero_1 :=
  SiegelGeometry.holds_for_admissible_forms.constant_zero_property
theorem admissible_polynomial_analyticity_of_core (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_section_polynomial_condition :=
  admissible_derivative_of_core o (admissible_constant_zero_of_paired_core o)
theorem admissible_vector_submodule_of_core (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.vector_submodule_of_matrix :=
  admissible_continuity_of_core o (admissible_lie_extension_compatible o) (exists_symplectic_action_with_shift_of_paired o) (analytic_polynomial_of_core o) (admissible_analytic_polynomial_of_core_1 o) (admissible_polynomial_analyticity_of_core o)
theorem admissible_regular_map_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_composition_condition_2 :=
  SiegelGeometry.holds_for_admissible_forms.analytic_regularity_property
theorem admissible_differential_field_of_core (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.differential_field_condition_11 :=
  admissible_regular_map_of_core o (dedekind_valuation_of_paired_core o) (siegel_valuation_ideal_of_core o) (admissible_constant_zero_of_paired_core o) (analytic_polynomial_of_core o)
theorem analytic_extension_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.local_analyticity_condition :=
  finite_scale_index.holds_after_finite_extension.analytic_map_continuous_1
theorem finite_family_after_extension (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.restricted_power_series_error_bound :=
  analytic_extension_of_paired_core o (dedekind_valuation_of_paired_core o)
theorem analytic_polynomial_of_paired_core_1 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_polynomial_hypothesis_7 :=
  finite_scale_index.holds_after_finite_extension.analytic_polynomial_hypothesis_holds_1
theorem paired_analytic_continuity_1 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.adjoint_eigenvalue_of_geometry :=
  finite_scale_index.holds_after_finite_extension.analytic_restriction_continuous
theorem extension_continuity_condition (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_subfield_of_analytic_continuity :=
  finite_scale_index.holds_after_finite_extension.H.analytic_regularity_condition_holds
theorem homogeneous_descent_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_subfield_condition :=
  extension_continuity_condition o (finite_extension_continuity_of_paired_core o)
theorem adjoint_mem_and_neg_eigenvalue_1 (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.adjoint_mem_and_neg_eigenvalue :=
  paired_analytic_continuity_1 o (dedekind_valuation_of_paired_core o) (homogeneous_descent_of_paired_core o)
theorem bounded_hypersurface_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.bounded_hypersurface_condition_2 :=
  arithmetic_polynomial_of_paired_core_1 o (divisibility_of_box_dimension_1 o) (differential_extension_of_paired_core o) (finite_type_extension_condition o) (analytic_continuity_of_paired_data o) (admissible_vector_submodule_of_core o) (admissible_differential_field_of_core o) (finite_family_after_extension o) (analytic_polynomial_of_paired_core_1 o) (adjoint_mem_and_neg_eigenvalue_1 o)
theorem lie_normalizer_reduction_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.lie_normalizer_reduction_2 :=
  finite_scale_index.L.normalizer_reduction_of_continuity (lie_norm_of_paired_core o) (lie_data_of_core o) (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o)
theorem paired_extension_continuity_1 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.continuity_of_differential_and_specialization :=
  finite_scale_index.holds_after_finite_extension.comp_add_vector
theorem paired_polynomial_relation (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.polynomial_specialization_of_degree_and_identity :=
  finite_scale_index.holds_after_finite_extension.addition_formula_derivatives
theorem finite_index_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.coordinate_field_of_extension_hypotheses :=
  SiegelGeometry.holds_for_admissible_forms.finite_index_property_of_analyticity
theorem finite_matrix_of_paired_core_1 (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.invariant_image_of_projection_trace_zero :=
  SiegelGeometry.holds_for_admissible_forms.analytic_differential_criterion_holds
theorem coordinate_field_of_paired_core_1 (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.coordinate_field :=
  finite_index_of_paired_core o (dedekind_valuation_of_paired_core o) (siegel_valuation_ideal_of_core o) (finite_matrix_of_paired_core_1 o)
theorem continuous_norm_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.differentiability_condition_46 :=
  SiegelGeometry.holds_for_admissible_forms.norm_continuity_1
theorem analytic_derivative_after_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.derivative_hypothesis_of_differential_conditions :=
  finite_scale_index.holds_after_finite_extension.P.analytic_derivative_bound_holds
theorem analytic_continuity_of_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_extension_of_torsion :=
  finite_scale_index.holds_after_finite_extension.H.differential_extension_of_torsion_holds
theorem admissible_forms_polynomial_condition (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_differential_hypothesis :=
  SiegelGeometry.holds_for_admissible_forms.is_connected_complex_polynomial_nonzero_locus
theorem differential_extension_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_extension_condition_2 :=
  analytic_continuity_of_extension o (admissible_forms_polynomial_condition o)
theorem analytic_differential_of_paired_core_3 (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_tangent_condition :=
  SiegelGeometry.holds_for_admissible_forms.analytic_tangent_condition_holds
theorem differential_norm_of_paired_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.smooth_action_condition_2 :=
  SiegelGeometry.holds_for_admissible_forms.differential_norm_bound_2
theorem zilber_pink_height_bound_of_core_2 (o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.projective_image_homogenization_principle :=
  analytic_differential_of_paired_core_3 o (differential_norm_of_paired_core o)
theorem differentiability_of_paired_core_2 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_of_continuity_and_extension :=
  finite_scale_index.holds_after_finite_extension.P.exists_finite_expression_family
theorem paired_core_continuity (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_extension_of_continuity_conditions :=
  finite_scale_index.holds_after_finite_extension.H.analytic_family_continuity_1
theorem continuity_after_finite_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuity_transfer :=
  finite_scale_index.holds_after_finite_extension.H.analytic_domain_condition_holds
theorem paired_continuity_condition (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuity_condition_33 :=
  continuity_after_finite_extension o (finite_extension_continuity_of_paired_core o)
theorem analytic_mvpolynomial_after_extension (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_extension_condition_41 :=
  paired_core_continuity o (finite_extension_continuity_of_paired_core o) (paired_continuity_condition o)
theorem analytic_polynomial_after_extension (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.rational_coefficient_differential_condition :=
  differentiability_of_paired_core_2 o (finite_extension_continuity_of_paired_core o) (analytic_mvpolynomial_after_extension o)
theorem paired_analytic_polynomial_condition (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_derivative_hypothesis_1 :=
  analytic_derivative_after_extension o (differential_extension_of_paired_core_1 o) (homogeneous_descent_of_paired_core o) (zilber_pink_height_bound_of_core_2 o) (analytic_polynomial_after_extension o)
theorem finite_extension_continuity (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuity_of_differential_subfield :=
  finite_scale_index.holds_after_finite_extension.analytic_continuation_condition_holds_2
theorem analytic_constancy_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_and_entire_of_lift :=
  finite_extension_continuity o (homogeneous_descent_of_paired_core o)
theorem polynomial_specialization_of_core_1 (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.arithmetic_family_specialization_condition :=
  paired_polynomial_relation o (dedekind_valuation_of_paired_core o) (coordinate_field_of_paired_core_1 o) (continuous_norm_of_core o) (paired_analytic_polynomial_condition o) (analytic_constancy_of_paired_core o)
theorem analytic_continuity_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.commutator_in_span_conjugate_differences :=
  paired_extension_continuity_1 o (dedekind_valuation_of_paired_core o) (siegel_valuation_ideal_of_core o) (polynomial_specialization_of_core_1 o)
theorem paired_continuity_bound (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.continuity_of_analytic_extension :=
  finite_scale_index.holds_after_finite_extension.SymplecticAnalysis.finite_criterion_of_specialization (dedekind_valuation_of_paired_core o)
theorem analytic_differential_of_paired_core_2 (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.analytic_differential_hypothesis_6 :=
  SiegelGeometry.holds_for_admissible_forms.analytic_differential_hypothesis_holds_1
theorem analytic_ball_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.analytic_curve_norm_growth_bound :=
  finite_scale_index.holds_after_finite_extension.AnalyticMap_3.exists_scalar_matrix (lie_norm_of_paired_core o) (lie_data_of_core o) (admissible_form_derivative_criterion o) (analytic_differential_of_paired_core_2 o)
theorem analytic_continuity_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.adjoint_span_continuity_condition :=
  paired_continuity_bound o (analytic_ball_of_paired_core o)
theorem integral_polynomial_condition_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.lattice_pair_integral_polynomial_condition :=
  finite_scale_index.holds_after_finite_extension.compare_compatible_matrix_images (canonical_heights_of_paired_core_1 o) (lie_normalizer_reduction_of_paired_core o) (analytic_continuity_condition_of_paired_core o) (analytic_continuity_of_paired_core o)
theorem polynomial_filtration_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.polynomial_filtration_condition_2 :=
  finite_scale_index.holds_after_finite_extension.top (lie_normalizer_reduction_of_paired_core o) (lie_norm_of_paired_core o) (lie_data_of_core o)
theorem paired_continuous_dependence (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.adjoint_span_continuation_condition :=
  finite_scale_index.holds_after_finite_extension.SymplecticAnalysis.bounded_algebraic_integer_of_matrix_bounds (finite_extension_differential_of_paired_core o)
theorem paired_extension_analyticity (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.uniform_bounds_of_derivative_and_valuation :=
  finite_scale_index.holds_after_finite_extension.exists_eventual_simultaneous_approximation (lie_norm_of_paired_core o)
theorem admissible_analytic_finiteness (_o : PairedCoreHypotheses) : is_admissible_matrix.holds_for_admissible_forms.special_linear_derivative_condition :=
  is_admissible_matrix.holds_for_admissible_forms.P.analytic_finite_family_condition_1
theorem admissible_polynomial_condition_of_core (_o : PairedCoreHypotheses) : is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_12 :=
  is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_holds_7
theorem uniform_extension_bounds_of_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.UniformBounds_1 :=
  paired_extension_analyticity o (admissible_analytic_finiteness o) (admissible_polynomial_condition_of_core o) (finite_extension_condition_of_paired_core o)
theorem paired_analytic_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.continuous_chart_condition_2 :=
  finite_scale_index.holds_after_finite_extension.continuous_symplectic_family_aux
theorem analytic_matrix_condition_of_core (o : PairedCoreHypotheses) : finite_scale_index.analytic_on_complex_ball.eventually_exists_automorphic_matrix :=
  finite_scale_index.analytic_on_complex_ball.P.analytic_matrix_bound (analytic_ball_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (lie_norm_of_paired_core o) (finite_extension_differential_of_paired_core o) (canonical_heights_of_paired_core_1 o)
theorem constraint_indicator_product_1 (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.constraint_indicator_product :=
  SiegelGeometry.holds_for_admissible_forms.constraint_indicator_product_identity
theorem joint_filtration_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.holds_for_admissible_forms.joint_observable_filtration :=
  SiegelGeometry.holds_for_admissible_forms.R.joint_observable_filtration_1
theorem paired_core_analytic_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_parameter_condition :=
  finite_scale_index.holds_after_finite_extension.analytic_parameter_condition_holds_1
theorem continuity_of_extension_data (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.continuous_parameter_condition :=
  finite_scale_index.holds_after_finite_extension.analytic_map_continuous
theorem analytic_extension_condition_29 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.weierstrass_of_torsion_and_differential :=
  finite_scale_index.holds_after_finite_extension.analytic_map_condition_holds_1
theorem weierstrass_arithmetic_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.weierstrass_arithmetic_condition_12 :=
  analytic_extension_condition_29 o (admissible_forms_of_paired_core o) (analytic_finiteness_of_paired_core o)
theorem polynomial_relation_after_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuity_condition_7 :=
  finite_scale_index.holds_after_finite_extension.analytic_continuity_condition_holds_3
theorem paired_analytic_mvpolynomial (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.local_section_analytic_continuity_condition :=
  continuity_of_extension_data o (weierstrass_arithmetic_of_paired_core o) (polynomial_relation_after_extension o)
theorem binary_cubic_value_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.binary_cubic_value_1 :=
  paired_core_analytic_extension o (admissible_forms_polynomial_condition o) (paired_analytic_mvpolynomial o)
theorem degree_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.arithmetic_polynomial_degree_condition_2 :=
  finite_scale_index.holds_after_finite_extension.exists_polynomial_relation_of_etale (finite_family_of_core o) (admissible_forms_analytic_continuity o) (constraint_indicator_product_1 o) (joint_filtration_of_core o) (binary_cubic_value_of_paired_core o)
theorem analytic_continuation_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.cocharacter_continuation_condition :=
  paired_analytic_extension o (dedekind_valuation_of_paired_core o) (siegel_valuation_ideal_of_core o) (admissible_lie_extension_compatible o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (analytic_matrix_condition_of_core o) (finite_extension_condition_of_paired_core o) (extension_condition_of_paired_core o) (degree_condition_of_paired_core o)
theorem admissible_forms_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.holds_for_admissible_forms :=
  paired_continuity_estimate o (finite_extension_differential_of_paired_core o) (extension_continuity_of_paired_core o) (paired_finiteness o) (paired_extension_finiteness o) (bounded_hypersurface_of_paired_core o) (integral_polynomial_condition_of_paired_core_1 o) (polynomial_filtration_of_paired_core o) (paired_continuous_dependence o) (uniform_extension_bounds_of_core o) (analytic_continuation_of_paired_core_1 o)
theorem metric_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.G.analytic_polynomial_hypothesis :=
  finite_scale_index.GroupActions.metric_condition_of_weighted_projectors (siegel_polynomial_elimination_of_paired_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o)
theorem group_analytic_polynomial_bound (o : PairedCoreHypotheses) : finite_scale_index.G.period_height_and_countable_cover_condition :=
  finite_scale_index.local_approximation_bound.eq_of_bottom_sequence (binary_polynomial_of_paired_core o) (canonical_heights_of_paired_core_1 o) (polynomial_continuity_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (finite_field_condition_of_core_2 o)
theorem group_polynomial_derivative_of_core (o : PairedCoreHypotheses) : finite_scale_index.G.polynomial_differentiability_condition_2 :=
  finite_scale_index.G.exists_iterate_stable_prime_subset (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o) (siegel_finiteness_of_paired_core o) (exists_symplectic_shift_of_paired_core o) (siegel_polynomial_elimination_of_paired_core o)
theorem group_subfield_analytic_condition (_o : PairedCoreHypotheses) : finite_scale_index.G.analytic_extension_of_bounded_solution :=
  finite_scale_index.G.analytic_extension_theorem
theorem group_finite_analytic_condition (_o : PairedCoreHypotheses) : finite_scale_index.G.intermediate_field_analytic_condition :=
  finite_scale_index.G.AnalyticNeighborhoods_1.has_deriv_at_deformation
theorem bounded_integral_solution_of_core (o : PairedCoreHypotheses) : finite_scale_index.G.BoundedIntegralSolution :=
  finite_scale_index.G.PartialSpecialization.fderiv_block_component (complex_norm_condition_of_paired_core o) (scaled_corrections_of_paired_core o)
theorem analytic_extension_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.G.analytic_extension_condition_55 :=
  group_subfield_analytic_condition o (siegel_condition_of_paired_core o) (group_finite_analytic_condition o) (bounded_integral_solution_of_core o)
theorem admissible_selector_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.G.is_admissible_selector :=
  finite_scale_index.G.exists_congruent_lift_of_small_coordinates (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (analytic_matrix_condition_of_core o) (finite_extension_condition_of_paired_core o) (extension_condition_of_paired_core o)
theorem group_analytic_polynomial_regularity (o : PairedCoreHypotheses) : finite_scale_index.G.polynomial_atlas_analytic_regularity :=
  finite_scale_index.holds_after_finite_extension.valuation_bound_of_derivation_stability (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o) (siegel_finiteness_of_paired_core o) (admissible_forms_analytic_continuity o) (constraint_indicator_product_1 o) (joint_filtration_of_core o) (binary_cubic_value_of_paired_core o) (admissible_polynomial_condition_of_core o) (finite_extension_differential_of_paired_core o) (uniform_extension_bounds_of_core o)
theorem analytic_index_condition_of_core (o : PairedCoreHypotheses) : finite_scale_index.G.compatible_threshold_extension_criterion :=
  finite_scale_index.GroupActions.invariant_forms_comparison (lie_trace_nondegenerate_of_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (number_field_of_paired_core_1 o)
theorem group_number_field_valuation (o : PairedCoreHypotheses) : finite_scale_index.G.siegel_family_number_field_valuation_condition :=
  finite_scale_index.G.IntegralPolynomials_2.rel (analytic_matrix_condition_of_paired_core_2 o) (analytic_ball_condition_of_paired_core o) (canonical_heights_of_paired_core_1 o) (abs_value_condition_of_paired_core o) (finite_field_condition_of_core_2 o)
theorem group_subfield_polynomial_condition (o : PairedCoreHypotheses) : finite_scale_index.G.intermediate_field_polynomial_condition_15 :=
  group_polynomial_derivative_of_core o (analytic_extension_of_paired_core_1 o) (finite_extension_differential_of_paired_core o) (admissible_selector_of_paired_core o) (group_analytic_polynomial_regularity o) (analytic_index_condition_of_core o) (metric_condition_of_paired_core o) (group_number_field_valuation o) (group_analytic_polynomial_bound o) (admissible_forms_of_paired_core_1 o) (finite_field_condition_of_core_2 o) (canonical_heights_of_paired_core_1 o) (module_condition_of_paired_core_1 o)
theorem compatible_threshold_extension (o : PairedCoreHypotheses) : finite_scale_index.CompatibleThresholdExtension :=
  paired_core_analytic_derivative o (abs_value_condition_of_paired_core o) (admissible_forms_of_paired_core_1 o) (finite_field_condition_of_core_2 o) (valuation_condition_of_paired_core_1 o) (metric_condition_of_paired_core o) (group_analytic_polynomial_bound o) (group_subfield_polynomial_condition o)
theorem subfield_descent_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.subfield_descent :=
  (box_differential_bound_of_paired_core o (exists_symplectic_shift_of_paired_core o) (complex_matrix_of_core o) (siegel_zilber_pink_height_bound o) (siegel_finiteness_of_paired_core o) (binary_polynomial_of_paired_core o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (module_condition_of_paired_core_1 o) (finite_field_condition_of_core_2 o) (valuation_condition_of_paired_core_1 o) (paired_core_implies_box_condition o) (approximation_of_paired_core o) (box_approximation_of_paired o) (dehomogenization_coeff_of_paired_core o) (valuative_field_theorem o)).2
theorem polynomial_matrix_property_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.small_range_lie_subspace_laws :=
  finite_scale_index.L.polynomial_continuity_of_trace_nondegenerate (lie_norm_of_paired_core o) (lie_data_of_core o) (lie_trace_nondegenerate_of_core o)
theorem analytic_differentiability_of_paired_core_1 (o : PairedCoreHypotheses) : finite_scale_index.analytic_differentiability_condition_2 :=
  finite_scale_index.analytic_on_complex_ball.B.exists_polynomial_relation_of_periodic (analytic_matrix_condition_of_paired_core_3 o)
theorem paired_polynomial_identity (_o : PairedCoreHypotheses) : finite_scale_index.N.siegel_polynomial_comparison :=
  finite_scale_index.N.AnalyticPolynomialMaps.count_1
theorem analytic_polynomial_comparison_of_core (_o : PairedCoreHypotheses) : SiegelGeometry.Count_1.analytic_polynomial_comparison_1 :=
  SiegelGeometry.Count_1.analytic_polynomial_comparison_holds
theorem paired_analytic_differential (_o : PairedCoreHypotheses) : finite_scale_index.N.analytic_differential_condition_6 :=
  finite_scale_index.N.AnalyticContinuity_13.slice
theorem finite_index_condition_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.N.filtration_analytic_differential_condition :=
  paired_analytic_differential o (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (number_field_of_paired_core_1 o)
theorem analytic_differential_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.N.compact_domain_coordinate_bound :=
  finite_scale_index.N.ContinuousMatrixMaps.norm_sq_mul_pow_le_sum_of_squares
theorem analytic_exponential_of_paired_core (_o : PairedCoreHypotheses) : finite_scale_index.N.polynomial_method_hypothesis_1 :=
  finite_scale_index.N.ContinuousMatrixMaps.analytic_exp_bound
theorem scale_polynomial_relation_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.differential_field_condition_15 :=
  paired_polynomial_identity o (analytic_polynomial_comparison_of_core o) (siegel_finiteness_of_paired_core o) (finite_scale_index_property o) (number_field_of_paired_core_1 o) (finite_index_condition_of_paired_core o) (analytic_differential_of_paired_core o) (analytic_exponential_of_paired_core o)
theorem polynomial_atlas_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.extension_polynomial_atlas_condition :=
  finite_scale_index.local_approximation_bound.polynomial_atlas_of_valuation (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (finite_field_condition_of_core_2 o)
theorem polynomial_bound_of_paired_core_1 (_o : PairedCoreHypotheses) : SiegelGeometry.polynomial_boundedness :=
  SiegelGeometry.DifferentialMatrices.siegel_polynomial_bound
theorem polynomial_bound_of_paired_core (o : PairedCoreHypotheses) : SiegelGeometry.complex_family_growth_of_derivative_test :=
  SiegelGeometry.DifferentialMatrices.polynomial_condition_of_elimination (polynomial_bound_of_paired_core_1 o) (siegel_polynomial_elimination_of_paired_core o)
theorem adjoint_mem_and_neg_eigenvalue_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.adjoint_mem_and_neg_eigenvalue :=
  finite_scale_index.finite_family_element.affine_height_le_of_pullback_vanishes (polynomial_bound_of_paired_core o) (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o)
theorem adjoint_translation_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.F.adjoint_translation_formula :=
  finite_scale_index.finite_family_element.homogeneous_quotient_span_eq_iff (lie_trace_nondegenerate_of_core o) (polynomial_matrix_property_of_paired_core o) (analytic_matrix_condition_of_paired_core_2 o) (finite_scale_index_property o) (finite_field_condition_of_core_2 o) (admissible_forms_of_paired_core_1 o) (complex_norm_condition_of_paired_core o) (finite_field_condition_of_paired_core_2 o) (siegel_finiteness_of_paired_core o) (exists_symplectic_shift_of_paired_core o) (polynomial_atlas_of_paired_core o) (adjoint_mem_and_neg_eigenvalue_of_paired_core o)
theorem polynomial_complexity_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.theta_locus_cardinality_criterion :=
  finite_scale_index.finite_family_element.polynomial_complexity_of_adjoint_translation (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (polynomial_matrix_property_of_paired_core o) (finite_field_condition_of_core_2 o) (valuation_reduction_of_paired_core_1 o) (analytic_differentiability_of_paired_core_1 o) (differential_condition_of_paired_core o) (scale_polynomial_relation_of_paired_core o) (polynomial_atlas_of_paired_core o) (adjoint_translation_of_paired_core o)
theorem paired_analytic_continuity (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.adjoint_span_continuity_hypothesis :=
  finite_scale_index.holds_after_finite_extension.uniform_analytic_continuity_1
theorem continuity_of_paired_extension (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuation_of_differential_subfield :=
  finite_scale_index.holds_after_finite_extension.continuous_evaluation_condition_holds
theorem analytic_extension_of_core_1 (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuation_condition_13 :=
  continuity_of_paired_extension o (homogeneous_descent_of_paired_core o)
theorem paired_analytic_extension_condition (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.differential_and_entire_terms_of_lift :=
  finite_scale_index.holds_after_finite_extension.analytic_continuity_condition_holds_8
theorem analytic_continuity_of_paired_core_3 (_o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_family_continuity_condition :=
  finite_scale_index.holds_after_finite_extension.analytic_extension_continuous
theorem weierstrass_integrality_of_paired_core (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.dedekind_weierstrass_of_integrality :=
  analytic_continuity_of_paired_core_3 o (siegel_differential_condition_of_core o) (joint_filtration_of_core o)
theorem polynomial_extension_of_paired_core_2 (o : PairedCoreHypotheses) : finite_scale_index.holds_after_finite_extension.analytic_continuity_condition_12 :=
  paired_analytic_extension_condition o (finite_family_of_core o) (admissible_forms_analytic_continuity o) (divisibility_of_box_dimension_1 o) (differential_extension_of_paired_core o) (homogeneous_descent_of_paired_core o) (constraint_indicator_product_1 o) (binary_cubic_value_of_paired_core o) (weierstrass_integrality_of_paired_core o)
theorem local_approximation_of_core (o : PairedCoreHypotheses) : finite_scale_index.local_approximation_bound :=
  paired_analytic_continuity o (finite_extension_differential_of_paired_core o) (finite_extension_condition_of_paired_core o) (admissible_polynomial_condition_of_core o) (analytic_extension_of_core_1 o) (polynomial_extension_of_paired_core_2 o) (integral_polynomial_condition_of_paired_core_1 o) (uniform_extension_bounds_of_core o)
theorem finite_scale_of_paired_core_2 (o : PairedCoreHypotheses) : PolynomialMethods_1.FiniteScaleHypotheses :=
  ⟨(compatible_threshold_extension o), (subfield_descent_of_paired_core o), (polynomial_complexity_of_paired_core o), (finite_field_condition_of_core_2 o), (abs_value_condition_of_paired_core o), (admissible_forms_of_paired_core_1 o), (local_approximation_of_core o), (scale_polynomial_relation_of_paired_core o)⟩

theorem consequences_of_model_lifting : finite_scale_index.CompatibleThresholdExtension := (finite_scale_of_paired_core_2 ⟨⟩).1
theorem both : PolynomialMethods_1.FiniteScaleHypotheses := finite_scale_of_paired_core_2 ⟨⟩

end PairedHypotheses
