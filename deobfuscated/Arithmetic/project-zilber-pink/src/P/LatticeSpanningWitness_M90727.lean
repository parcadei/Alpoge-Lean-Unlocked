import P.ExistsQuarticDuplicationMatrix_M81240
import P.CanonicalThetaRelation_M05744
import P.PolynomialEstimateOfValuationData_M17577
import P.MinimalEngelLeOfMem_M54721
import P.ExistsFiniteFiberOffExceptionalSet_M16484
import P.ExistsKernelVectorOrBoundedMultiplier_M74095
import P.HolomorphicBoundOfPolynomialMul_M12299
import P.HomogeneousSystemOfIntegralExtension_M79768
import P.BoundedPresentationTransfer_M86550
import P.EventuallyNormSubFderivLeSecondVariabl_M40884
import P.BoundedArithmeticThetaMonoCongr_M22109
import P.ExistsExponentialCountingParameters_M37834
import P.ExistsFactorialUnitThresholdOfStd_M38972
import P.ContDiffAndPolynomialOfLinearGenerator_M74158
import P.EvalComplexityBound_M90390
import P.IsIntegralOfPrimeLocalTests_M79204
import P.ExistsRationalShiftDiagonal_M86350
import P.ExistsBoundedLocalIdealExpansion_M65664
import P.LocalComponentLifting_M26917
import P.TransferInvariantValuationPredicate_M68763
import P.LieWordBoundOfInjectiveSumElim_M63997
import P.ContDiffClmApplyOfContDiff_M66556
import P.AlgebraicIndependentOfAdjoinEqTop_M40842
import P.FinrankAdjoinLeCardOfGaloisLabels_M50459
import P.ExistsColumnChoiceForDetProduct_M79180
import P.AlgebraicRelationOfCofiniteSpecializat_M15755
import P.CoefficientBoundOfAlgebraicIndependenc_M75278
import P.OperatorFamilyLipschitzBound_M84225
import P.ExistsFiniteValuationNeighborhood_M14046
import P.EventuallyConstantAdjoinOfUltralimit_M44693
import P.MapAevalEqZeroOfKerLe_M85267
import P.IsTranscendenceBasisSumElim_M75183
import P.TendstoOfFlatValuationTransfer_M91826
import P.LieWeightGenerator_M65558
import P.AnalyticPolynomialOfValuationAlgebra_M76230
import P.EvalEqZeroOfMappedThetaVanishing_M61839
import P.ExistsIndependentSubfamilySpanEq_M14436
import P.HomogeneousMemSpanOfDegreeGt_M84662
import P.AnalyticCoordinatesOfInjectiveDeriv_M82146
import P.ContDiffClmApplyOfContDiff_M74740
import P.ExistsIntegralCommutatorExpansion_M60875
import P.IsTranscendenceBasisSumElim_M28309
import P.ExistsBoundedDegreeMap_M26880
import P.MatrixBoundsOfEntrywiseApprox_M32342
import P.ExistsHomogeneousOfBoundedPolynomial_M17006
import P.ExistsFiniteDimensionalCoordinateAlgeb_M95751
import P.AffineLieMorphismOfTorsionFixed_M66426
import P.RowMatrixSubmodule_M84336
import P.CircleFractionZeroIffDvd_M81630
import P.RootBracketEqCartanEntry_M98145
import P.ExistsNonzeroMinorAndLargerVanish_M82421
import P.SubmoduleBoundOfCompatibleValuations_M85847
import P.NormGroupErrorLe_M92151
import P.ExistsColumnChoiceForDetProduct_M84407
import P.AdjointOrbitApproximation_M71761
import P.AckLowerBounds_M66202
import P.NatCastMulProductNonneg_M51224
import P.DotProductMulVecEqTraceAdMul_M21012
import P.TotallyRealOfRealRoots_M30496
import P.EigenvalueMemMinpolyRoots_M48893
import P.ExistsPolynomialContainingInterfield_M43634
import P.AevalApplyEigenvector_M45143
import P.PositiveRealHermitianFormOfPosDef_M27453
import P.RecursiveDegreeBoundMul_M96055
import P.MatrixReductionOfAuxiliaryBounds_M17392
import P.TransferInvariantValuationPredicate_M34189
import P.BoundedMultiplierOfCellBounds_M41773
import P.MemRootCorootDataIffAdMulVecEqZero_M75908
import P.ExistsEmbeddingTranscendentalImage_M45664
import P.PrimeDegreeBoundsMapCastIntMatrix_M00925

set_option autoImplicit false
namespace finite_scale_index.indexed_polynomial_row.box_parametrization_principle
def LatticeSpanningWitness : Prop :=
  SiegelGeometry.F.zilber_pink_height_bound_13 ∧ SiegelGeometry.F.complex_automorphism_orbit_laws ∧ SiegelGeometry.F.exists_symplectic_action_with_shift ∧ SiegelGeometry.F.coordinate_field ∧ SiegelGeometry.F.projective_image_homogenization_principle ∧ SiegelGeometry.F.prime_level_subgroup_1 ∧ SiegelGeometry.F.zilber_pink_height_conjecture ∧ SiegelGeometry.F.BinaryPolynomial_1 ∧ SiegelGeometry.valuation_reduction_principle ∧ SiegelGeometry.coefficientNorm_1 ∧ SiegelGeometry.nondegenerate_matrix_conditions ∧ SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis ∧
  SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property ∧ MatrixSubmoduleGeometry.constraint_indicator_product ∧ Sym_100.local_automorphism_compatibility_criterion ∧ valuation_reduction_principle ∧ analytic_differentiability_condition_2 ∧ unlikely_intersection_height_bound ∧ absolute_value_hypothesis ∧ bounded_relation_of_valuation_cover ∧ alg_of_size_of_invariant_siegel_quot ∧ local_approximation_bound ∧ galois_level_hom_compatibility ∧ polynomial_family_property_1 ∧ F.CanonicalHeights_1 ∧ F.lie_trace_nondegeneracy ∧ F.polynomial_continuity_condition_17 ∧ F.lie_normalizer_reduction_2 ∧ F.continuous_polynomial_condition_36 ∧
  F.polynomial_continuity_condition_4 ∧ F.card_common_zeros_le_of_not_dvd ∧ F.polynomial_elimination_condition_11 ∧ F.multivariate_polynomial_hypothesis_2 ∧ F.multivariate_polynomial_data_condition ∧ F.mv_polynomial_elimination_property ∧ F.exists_general_position_point_in_open ∧ Lie.bounded_convex_lie_chart_laws ∧ Lie.matrix_extension_property ∧ N.analytic_matrix_condition_17 ∧ N.zilber_pink_height_bound_13 ∧ N.theta_locus_cardinality_criterion ∧ analytic_on_complex_ball.smooth_continuity_condition_2 ∧ analytic_on_complex_ball.analytic_matrix_hypothesis ∧ analytic_on_complex_ball.finite_family_type ∧
  analytic_on_complex_ball.Y.continuous_residue_condition ∧ analytic_on_complex_ball.analytic_matrix_condition ∧ holds_after_finite_extension.differential_continuity_condition_36 ∧ holds_after_finite_extension.uniform_valuative_condition ∧ holds_after_finite_extension.analytic_regularity_3 ∧ RationalBoxApproximation.analytic_differential_condition_15 ∧ RationalBoxApproximation.analytic_differential_condition_7 ∧ RationalBoxApproximation.exists_local_differentiable_parametrization ∧ analytic_matrix_data.monic_division_continuity_condition ∧ analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound ∧ fib_100.binary_cubic_value_1 ∧ fib_100.integer_exponent_data ∧ fib_100.K ∧
  fib_100.multivariate_polynomial_analytic_hypothesis ∧ fib_100.exists_dvd_of_box_dimension ∧ fib_100.differential_continuity_condition_35 ∧ fib_100.even_theta_number_field_differential_condition ∧ fib_100.joint_weight_filtration ∧ fib_100.siegel_uniformization_of_galois_compatibility ∧ fib_100.tagged_matrix_inverse_separation_condition ∧ fib_100.stabilizer_lift_compatibility ∧ fib_100.series_evaluation_algebra ∧ fib_100.adjoint_span_continuity_condition ∧ fib_100.adjoint_exp_orbit_criterion ∧ fib_100.graded_fraction_polynomial_condition ∧ fib_100.adjoint_mem_and_neg_eigenvalue ∧ fib_100.multivariate_polynomial_condition_29 ∧ fib_100.polynomial_analyticity_condition_1 ∧
  fib_100.polynomial_approximation_condition ∧ fib_100.analytic_mv_polynomial_condition ∧ fib_100.analytic_condition_on_polynomials ∧ growth_subalgebra.valued_polynomial_condition_4 ∧ H.theta_exponential_bounds ∧ H.SiegelPolynomialCharts.descent_polynomial_specialization_condition ∧ Z.polynomial_identity_condition_5 ∧ Z.algebraic_dependence_condition_2 ∧ Z.global_valuation_condition_4 ∧ Z.number_field_valuation_hypothesis_1 ∧ IntegralValuations_3.valuation_conditions_comap_iff ∧ W.galois_label_integrality_condition ∧ polynomial_differentiation_condition_1.monomial_parameter_count_condition ∧ polynomial_differentiation_condition_1.zilber_pink_height_conjecture ∧
  polynomial_differentiation_condition_1.finite_fiber_closure ∧ polynomial_differentiation_condition_1.differential_growth_condition ∧ polynomial_differentiation_condition_1.scale_dominance_valuation_extension ∧ polynomial_differentiation_condition_1.torus_action_on_weight_vectors
theorem all (o : LatticeSpanningWitness) {S : DerivationEmbeddingInvariance} (_ : polynomial_differential_condition_15.even_theta_size_condition S) (x : Ext S) :
    E.polynomial_bound_in_finrank_and_height S ∧ number_field_valuation_condition_65 S ∧ prime_map_matrix_norm_bound ∧ number_field_absolute_value_condition_17 S ∧ global_valuation_condition_1 S ∧ square_corner_polynomial_hypothesis S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 
    _, _, _, _, _, _, _, _, _, _⟩ := o
  obtain ⟨⟨_, _, _, _, -⟩, ⟨-, _, -⟩, ⟨_, _, -, _, -⟩, ⟨_, -, -, _⟩, -, _, -, _, -, -, _, -⟩ := id x
  have := weierstrass_series_ideal.integral_polynomial_principle_1; have := weierstrass_series_ideal.finrank_adjoin_le_card_of_galois_labels; have := weierstrass_series_ideal.exists_bounded_conjugate_fields; have := PolynomialExtension.exists_derivative_valuation_step; have := GeometricallyPrimeLinearPresentation.exists_bounded_coordinate_translates; have := EventuallyRingHom.eq_zero_of_grid_vanishing; have := EventuallyRingHom.low; have := EventuallyRingHom.lie_weight_generator
  have := EventuallyRingHom.analytic_coordinates_of_injective_deriv; have := EventuallyRingHom.matrix_norm_estimate; have := EventuallyRingHom.matrix_complexity; have := EventuallyRingHom.matrix_norm_property; have := polynomial_relation_condition_holds_9; have := MatrixNorm.lie_comparison_vanishing_bound; have := PrimeContinuity.lie_102
  have := LT.A.K.minimal_polynomial_prime_condition_holds; have := E.LocalIdealExpansions.period_matrix_positive_and_eigen; have := IntegralFieldExtensions_4.X.polynomial_evaluation_condition_holds_8; have := IntegralFieldExtensions_4.polynomial_substitution_condition_holds_2; have := idempotent_component_hom.Q.exists_multiple_of_eigenvalue_mem; have := idempotent_component_hom.Q.finite_integer_condition_2
  have := E7.analytic_continuation_bound; have := E7.prime_centroid_estimate; have := E7.number_field_polynomial_method; have := E7.minimal_polynomial_condition_9; have := E7.finite_submodule_criterion
  have := E7.prime_valuation_condition_holds; have := E7.number_field_prime_criterion; have := finite_submodule_condition_7; have := polynomial_measure_bound_9; have := integral_polynomial_hypothesis.vector_submodule_of_matrix.valuation_growth_condition_holds; have := finitary_prime_condition.EventuallyRingHom.van_200
  have := E7.analytic_polynomial_criterion_17; have := finitary_prime_condition.integral_polynomial_condition_34; have := finitary_prime_condition.intermediate_field_matrix_condition_holds; have := finitary_prime_condition.MatrixAction.prime_matrix_integrality
  have : E.comm_ring_condition.prime_continuity_condition := by apply E.comm_ring_condition.augmented_variable_weight <;> with_reducible assumption
  have : linearized_chart_valuation_condition := by apply R.theta_valuation_of_matrix_condition (S := S) <;> with_reducible assumption
  have : hypersurface_size_condition_1 := by apply AlgebraicFunctions.number_field_property_of_siegel <;> with_reducible assumption
  have : differential_polynomial_condition_5 := by apply differential_independence_3.finite_type_of_differential_continuity <;> with_reducible assumption
  have : graded_vanishing_filtration_bound_2 := by apply differential_independence_3.canonical_height_reduction <;> with_reducible assumption
  have : analytic_differentiability_condition_3 := by apply differential_independence_3.algebraic_independence_of_dense_image <;> with_reducible assumption
  have : dedekind_domain_condition_22 := by apply PolynomialExtension.add <;> with_reducible assumption
  have : prime_field_condition_10 := by apply PolynomialExtension.pow_mem_span_of_homogeneous <;> with_reducible assumption
  have : polynomial_differentiation_condition := by apply differential_independence_3.field_product_uniform_bound <;> with_reducible assumption
  have : scaling_hypothesis := by apply differential_independence_3.prime_level_binary_polynomial_condition <;> with_reducible assumption
  have : hypersurface_action_compatibility := by apply differential_independence_3.height_bound_of_valuation_bounds <;> with_reducible assumption
  have : reduction_finite_matrix_condition := by apply AlgebraicFunctions.theta_differential_of_height (S := S) <;> with_reducible assumption
  have : idempotent_component_hom.annihilator_analytic_continuation := by apply idempotent_component_hom.Q.pull <;> with_reducible assumption
  have : idempotent_component_hom.arithmetic_field_condition_2 := by apply idempotent_component_hom.Q.dou_100 <;> with_reducible assumption
  have : local_test_polynomial_differential_condition S := And.right (by apply idempotent_component_hom.Q.analytic_prime_of_continuity <;> with_reducible assumption)
  have : IntegralFieldExtensions_4.bounded_integral_lie_matrix_realization S := by apply idempotent_component_hom.Q.integral_extension_interpolation <;> with_reducible assumption
  have : absolute_value_height_condition S := by apply GeometricallyPrimeLinearPresentation.operator_family_lipschitz_bound <;> with_reducible assumption
  have : number_field_absolute_value_condition_17 S := by apply AlgebraicFunctions.valuation_polynomial_of_nondegeneracy <;> with_reducible assumption
  have : polynomial_valuation_condition_13 := by apply AlgebraicFunctions.exists_polynomial_split_frame <;> with_reducible assumption
  have : finite_matrix_bound_1 S := by apply AlgebraicFunctions.even_theta_matrix_condition_1 <;> with_reducible assumption
  have : global_valuation_condition_1 S := by apply AlgebraicFunctions.polynomial_derivative_of_theta_relations <;> with_reducible assumption
  have : square_corner_polynomial_hypothesis S := by apply analytic_polynomial_of_valuation_algebra <;> with_reducible assumption
  have : idempotent_component_hom.indexed_substitution_condition := by apply idempotent_component_hom.Q.bounded_comparison_of_total_degree <;> with_reducible assumption
  have : idempotent_component_hom.uniform_projective_property := by apply idempotent_component_hom.Q.submodule_estimate_of_analytic_bounds <;> with_reducible assumption
  have : idempotent_component_hom.conjugate_theta_scaling_condition := by apply idempotent_component_hom.Q.continuous_projection_det <;> with_reducible assumption
  have : idempotent_component_hom.polynomial_specialization_condition_7 := by apply idempotent_component_hom.Q.coordinate_dependence <;> with_reducible assumption
  have : idempotent_component_hom.intermediate_field_matrix_condition_2 := by apply idempotent_component_hom.Q.eventually_analytic_orbit_relation <;> with_reducible assumption
  have : idempotent_component_hom.exists_vanishing_component_of_large_order S := by apply idempotent_component_hom.Q.analytic_condition_of_even_theta_relations <;> with_reducible assumption
  have : idempotent_component_hom.parametric_polynomial_prime_condition := by apply idempotent_component_hom.Q.finite_condition_of_fiber_closure <;> with_reducible assumption
  have : IntegralFieldExtensions_4.weierstrass_field_condition S := by apply IntegralFieldExtensions_4.box_parametrization_principle.signed_permutation_count_le <;> with_reducible assumption
  have : number_field_valuation_condition_101 S := by apply idempotent_component_hom.Q.integral_extension_polynomial_relation <;> with_reducible assumption
  have : minimal_polynomial_prime_condition_2 S := by apply IntegralFieldExtensions_4.decode_assignment.theta_polynomial_of_trace <;> with_reducible assumption
  have : minimal_prime_count_and_generator_bounds := by apply differential_independence_3.eval_eq_zero_of_mapped_theta_vanishing <;> with_reducible assumption
  have : bounded_integer_quantification_condition := by apply differential_independence_3.derivation_coordinate_valuation <;> with_reducible assumption
  have : complex_solution_set := by apply PrimeMatrices_2.symplectic_comparison_of_auxiliary_bounds <;> with_reducible assumption
  have : prime_minpoly_condition := by apply BoundedLieFiltration.minpoly_condition_of_field_condition <;> with_reducible assumption
  have : pair_of_lie_weight_reduction := by apply LT.A.K.prime_condition_of_coefficients <;> with_reducible assumption
  have : E7.number_field_minpoly_condition_3 := by apply E7.box_residue.exists_finite_dimensional_coordinate_algebra <;> with_reducible assumption
  have : E7.intermediate_field_analyticity_1 := by apply E7.number_field_minpoly_criterion <;> with_reducible assumption
  have : finitary_prime_condition.polynomial_field_descent_condition := by apply finitary_prime_condition.Ab.finite_matrix_condition_of_modular <;> with_reducible assumption
  have : prime_minimal_polynomial_condition S := by apply E7.matrix_bound_of_differential_estimates <;> with_reducible assumption
  have : signed_level_compact_cover_criterion S := by apply E7.exists_column_choice_for_det_product <;> with_reducible assumption
  have : cocharacter_continuity_condition_1 S := by apply E7.siegel_height_consequence <;> with_reducible assumption
  have : minimal_polynomial_prime_condition S := by apply E7.theta_minpoly_prime_condition <;> with_reducible assumption
  have : number_field_valuation_condition_65 S := by apply E7.finite_generation_of_bounded_representatives <;> with_reducible assumption
  have : finitary_prime_condition.scaled_presentation_condition := by apply finitary_prime_condition.Adj_101.number_field_condition_of_height_bound <;> with_reducible assumption
  have : matrix_submodule_stability := by apply MatrixPolynomialSpectrum.compatibility_of_iteration <;> with_reducible assumption
  have : matrix_submodule_generation := by apply finitary_prime_condition.Adj_101.row_matrix_submodule <;> with_reducible assumption
  have : continuous_derivative_bound_1 := by apply MatrixRowActions.idempotent_fixed_of_congruence <;> with_reducible assumption
  have : exists_multiplier_for_rebased_analytic_tests := by apply MatrixRowActions.move <;> with_reducible assumption
  have : smooth_coordinate_condition := by apply integral_property_of_matrix_extension <;> with_reducible assumption
  have : weighted_pullback_of_analytic_tests := by apply matrix_submodule_of_extension <;> with_reducible assumption
  have : prime_map_matrix_norm_bound := by apply MatrixSubmodules_5.successor_field_condition (S := S) <;> with_reducible assumption
  have : bounded_hypersurface_condition_2 := by apply exists_quartic_duplication_matrix (S := S) <;> with_reducible assumption
  obtain ⟨_, _⟩ : maximal_valuation_difference S ∧ intertwining_and_projection_identities S := by apply canonical_theta_relation <;> with_reducible assumption
  have : modular_divisibility S := by apply R.theta_valuation_of_approximation <;> with_reducible assumption
  have : E.polynomial_bound_in_finrank_and_height S := by apply R.matrix_reduction_of_height_bounds <;> with_reducible assumption
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_reducible assumption
end finite_scale_index.indexed_polynomial_row.box_parametrization_principle
