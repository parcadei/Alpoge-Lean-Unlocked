import P.PowLeSpanBoundedMonomials_M70442
import P.GOfLefschetzAndSymmetricOperators_M09591
import P.ValuationNatCastEqOneOfNotDvd_M35865
import P.IsIntegralOfPrimeLocalTests_M71454
import P.SubspaceDivisorData_M67926
import P.MemCentralizerPairIff_M15104
import P.RationalBoxApproximation_M21107
import P.Matrix_Submod_M32860
import P.ExistsNonarchimedeanApproximation_M41989
import P.ExistsCommonCoordinateIndexing_M27992
import P.ExistsCongruentFactor_M58905
import P.BilinearZeroAndSelf_M19667
import P.BlockMulJEqJMulInvParam_M10070
import P.UniformBoundsOfCertificates_M86346
import P.ExistsUniformFixedSpaceBounds_M59893
import P.TendstoOfFlatValuationTransfer_M88342
import P.ScaledBallMeanLeIntegral_M53216
import P.ExistsBoundedIndexSpanningFamily_M48071
import P.PrimeBoundOfIntegrality_M10036
import P.ExistsSubstHomPreservingConstant_M16914
import P.NormSqMulPowLeSumOfSquares_M44676
import P.ComplexCastMatrixMul_M64754
import P.SplitFramePolynomialBound_M77980
import P.ExistsBoundedAnnihilatorOfAeval_M86903
import P.IsRelativeDerivation_M31988
import P.ExistsMultipleOfEigenvalueMem_M73688
import P.MatrixBoundsOfEntrywiseApprox_M26835
import P.CoeffMem_M79770
import P.TwistedTraceFormApply_M78409
import P.LinearFactorPowDvdOfWeightGap_M12222
import P.MatrixBoundsOfEntrywiseApprox_M72728
import P.EventuallyReduceMulSpanPow_M52378
import P.ExistsBoundedDegreeMap_M84066
import P.EqZeroOfPairingZero_M97348
import P.ProjectionMemWeightSpace_M19062
import P.DifferentialIntegralityHolds_M68956
import P.MemRangeIffFixed_M99962
import P.ArithmeticFamilyMono_M77201
import P.IteratedRatioAnalyticCriterion_M71984
import P.FieldConditionOfPolynomialMethod_M62776
import P.PrimeLevelGroupMembership_M43640
import P.SeparatingLevelMono_M59733
import P.SeparatingCoordinatesMono_M04725

set_option autoImplicit false
namespace finite_scale_index.indexed_polynomial_row.box_parametrization_principle
open finitary_prime_condition
theorem exists_quartic_duplication_matrix (_ : SiegelGeometry.F.zilber_pink_height_bound_13) (_ : analytic_on_complex_ball.smooth_continuity_condition_2) (_ : F.lie_normalizer_reduction_2) (_ : E.graded_fraction_analytic_polynomial_bound) (_ : linearized_chart_valuation_condition) (_ : hypersurface_size_condition_1) (_ : scaling_hypothesis) (_ : polynomial_differentiation_condition) (_ : differential_polynomial_condition_5) (_ : hypersurface_size_condition) {S : DerivationEmbeddingInvariance}
    (_ : polynomial_differentiation_condition_1.even_theta_size_condition S) : bounded_hypersurface_condition_2 := by
  have := number_field_extension_condition_holds_7; have := determinant_product_equations_of_nilpotent_ad; have := number_field_subextension_criterion_1; have := differential_coordinate_formula; have := complex_matrix_hypotheses_1; have := differential_integrality_holds_1; have := valuation_comparison_condition_holds_1
  have := number_field_criterion_4; have := valuation_extension_property_6; have := projection_injectivity_and_trace_identity; have := uniform_transform_estimate; have := intermediate_field_matrix_condition_holds; have := analytic_polynomial_of_torsion
  have := EventuallyRingHom.valuation_condition_of_degree_bounds; have := EventuallyRingHom.intermediate_field_comparison_holds; have := EventuallyRingHom.exists_local_derivation_coordinates; have := EventuallyRingHom.number_field_subextension_condition_holds; have := EventuallyRingHom.van_200; have := EventuallyRingHom.exists_multiple_of_eigenvalue_mem; have := EventuallyRingHom.minpoly_eq_of_monic_irreducible
  have := MatrixAction.prime_matrix_integrality; have := MatrixAction.set; have := TwoPointTestFunction.uniform_bound_of_projective_generators; have := OrderedFamilyIso.ordered_family_iso_of_conjugate_lattice; have := preserves_invariant_tensors.analytic_exp_bound
  have : polynomial_method_hypothesis := by apply polynomial_method_of_field_extension <;> with_reducible assumption
  have : stabilizer_index_and_conjugate_bounds := by apply PrimeMatrixOrbits.iterated_ratio_analytic_criterion <;> with_reducible assumption
  have : scalar_field_condition_1 := by apply PrimeMatrixOrbits.field_condition_of_polynomial_method <;> with_reducible assumption
  have : local_subgroup_index_comparison_condition := by apply interfield_of_polynomial_extension <;> with_reducible assumption
  have : polynomial_scalar_condition := by apply intermediate_field_of_quadratic_bound <;> with_reducible assumption
  have : finitary_prime_condition.tagged_matrix_inverse_separation_condition := by apply intermediate_field_of_extension <;> with_reducible assumption
  have : local_conjugate_weight_compatibility := by apply BoundedArithmeticTheta.prime_quotient_substitution_relations <;> with_reducible assumption
  have : number_field_scalar_condition_1 := by apply BoundedArithmeticTheta.field_comparison_of_weight_bound <;> with_reducible assumption
  have : field_valuation_hypothesis := by apply BoundedArithmeticTheta.cont_diff_and_polynomial_of_linear_generators <;> with_reducible assumption
  have : sized_presentation_condition := by apply subspace_weight.exists_bounded_degree_map <;> with_reducible assumption
  have : sized_field_descent_condition := by apply MatrixSubspaces.eq_zero_of_pairing_zero <;> with_reducible assumption
  have : hypersurface_size_condition_2 := by apply IntermediateRingOfIntegers.exists_injective_matrix_extension <;> with_reducible assumption
  have : sized_field_extension_condition := by apply integral_of_differential_integrality <;> with_reducible assumption
  have : polynomial_coefficient_condition_5 := by apply MatrixAction.level_presentation_criterion <;> with_reducible assumption
  have : scale_step_realization := by apply MatrixAction.matrix_specialization_of_nonzero_coord <;> with_reducible assumption
  have : polynomial_field_descent_condition := by apply Ab.finite_matrix_condition_of_modular <;> with_reducible assumption
  have : scalar_field_extension_condition := by apply MatrixAction.finite_condition_of_coefficients <;> with_reducible assumption
  have : scaled_presentation_condition := by apply Adj_101.number_field_condition_of_height_bound <;> with_reducible assumption
  have : polynomial_method_condition_1 := by apply Adj_101.analytic_pullback_of_unit_mul <;> with_reducible assumption
  have : period_lattice_pairing_1 := by apply IntegralMatrix.exists_uniform_fixed_space_bounds <;> with_reducible assumption
  have : sized_field_height_bound := by apply NumberFieldPrimes.modular_condition_of_integrality <;> with_reducible assumption
  have : subfield_generation_condition_2 := by apply Adj_101.exists_complex_point_of_maximal_ideal <;> with_reducible assumption
  have : scalar_field_descent_condition := by apply ModularMatrix_2.modular_condition_of_local_coordinates <;> with_reducible assumption
  have : number_field_subextension_condition := by apply valuative_approximation.prime_bound_of_integrality <;> with_reducible assumption
  have : complex_transform_relation := by apply valuative_approximation.uniform_bound_self_adjoint_integral_matrix <;> with_reducible assumption
  have : matrix_action_bound := by apply RootCorootAxioms.exists_subst_hom_preserving_constant <;> with_reducible assumption
  have : scalar_extension_condition_1 := by apply RootCorootAxioms.scaled_from_cols_weight_le <;> with_reducible assumption
  have : local_coordinate_bound_of_large_subset := by apply PrimeFieldMatrix.eventually_mem_span_over_subring <;> with_reducible assumption
  apply ArithmeticRepresentations.polynomial_value_reconstruction_of_blocks S <;> with_reducible assumption
end finite_scale_index.indexed_polynomial_row.box_parametrization_principle
