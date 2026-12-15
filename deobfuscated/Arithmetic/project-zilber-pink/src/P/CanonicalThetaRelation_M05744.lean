import P.UniformBoundOfProjectiveGenerators_M55092
import P.DerivationFrameBaseChange_M34427
import P.DifferentialEliminationBound_M53497
import P.DeformedAnticommutator_M25161
import P.MemOfIterateSmulRelation_M77584
import P.NormLtOneOfTraceBounds_M46608
import P.TendstoOfFlatValuationTransfer_M72224
import P.VanishingOfBaseFieldVanishing_M14600
import P.CoeRestrictedAutomorphism_M13346
import P.IntegerRingValuationCondition_M94783
import P.ExistsResidueSpecialization_M52226
import P.AdjointRelationOfComparison_M30031
import P.PrimeFieldPrincipleHolds_M45979
import P.NumberFieldPrime_M86318
import P.PolynomialOfNumberFieldPrime_M56391
import P.PrimeArithmeticBound_M88386
import P.GaloisLevelCompatibility_M03229
import P.ExistsMonicAnnihilatorOfCommute_M99025
import P.AevalIntCastRat_M50212
import P.IsSemisimpleAdOfCommuting_M23688
import P.FiniteLieIdealLocus_M16934
import P.MapAd_M23435
import P.WeightedMonomialMem_M12469
import P.AnalyticPolynomialOfLieReduction_M10736
import P.ExistsAdjointKernelVector_M57045
import P.ExistsUniformValuationBoundOfIsAlgebra_M81845
import P.SmallRangeMeasureTransfer_M08171
import P.ExistsRingMapsWithNilpotentImages_M05983
import P.TendstoOfFlatValuationTransfer_M84176
import P.LieRepresentationOfAdjointGeneration_M69091
import P.TraceSpanOfPairedScalars_M62493
import P.ExistsIntermediateFieldDescent_M21734
import P.FactorialSmulAlternatingExpansion_M02475
import P.PolynomialRelationConditionHolds_M95707
import P.IsRelativeDerivation_M31988
import P.BoundedGeneratedFamilyTransfer_M38170

set_option autoImplicit false
namespace finite_scale_index.indexed_polynomial_row.box_parametrization_principle
open integral_polynomial_hypothesis
theorem canonical_theta_relation (_ : F.CanonicalHeights_1) (_ : F.lie_trace_nondegeneracy) (_ : F.lie_normalizer_reduction_2) (_ : F.continuous_polynomial_condition_36) (_ : valuation_reduction_principle) (_ : unlikely_intersection_height_bound) (_ : fib_100.stabilizer_lift_compatibility) (p : IntegralValuations_3.valuation_conditions_comap_iff) (d : SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (r : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property)
    {S : DerivationEmbeddingInvariance} (x : Ext S) (_ : number_field_valuation_condition_65 S) (_ : linearized_chart_valuation_condition) : maximal_valuation_difference S ∧ intertwining_and_projection_identities S := by
  have := x.ar.2.2.1
  have := integer_ring_valuation_condition; have := B.derivative_in_chart; have := B.adjoint_transform_sub_valuation_le; have := prime_field_principle_holds_1; have := number_field_prime; have := prime_arithmetic_bound_2; have := nonempty_prime_analytic_family_of_generated
  have := commutation_and_orthogonal_matrix_decomposition; have := finite_differentiation; have := admissible_height_parameters_1; have := A.polynomial_number_field_valuation; have := A.valuation_property_of_number_field; have := A.level_presentation_criterion; have := A.number_field_valuation_condition_holds_15; have := vector_submodule_of_matrix.determinant_equations_of_frame
  have := vector_submodule_of_matrix.valuation_growth_condition_holds; have := EventuallyRingHom.matrix_complexity; have := EventuallyRingHom.matrix_norm_property; have := polynomial_relation_condition_holds_9; have := finitary_prime_condition.EventuallyRingHom.valuation_condition_of_degree_bounds; have := finitary_prime_condition.EventuallyRingHom.van_200; have := E.bounded_generated_family_transfer; have := period_pairing_exists
  have c : E.analytic_matrix_condition_17 → absolute_value_bound_statement := fun c => absolute_value_bound_of_valuation_property c p d r
  have : E.analytic_matrix_condition_17 → finite_place_valuation_condition := fun h => CompatibleLevelOperators.prime_bound_of_valuation admissible_height_parameters_1 (c h) integer_ring_valuation_condition B.derivative_in_chart
  have : kernel_generator_valuation_condition := by apply polynomial_of_number_field_prime <;> with_reducible assumption
  have : algebraic_ratio_approximation := by apply analytic_polynomial_of_lie_reduction <;> with_reducible assumption
  have : product_locus_dimension_bound_1 := by apply product_dimension_of_stabilizer_lift <;> with_reducible assumption
  have : integer_kernel_valuation_condition := by apply vector_submodule_of_matrix.clear_denominators_of_polynomial_relation <;> with_reducible assumption
  have : root_coroot_compatibility_3 := by apply IntegralLinearAlgebra.uniform_points_of_uniform_bounds <;> with_reducible assumption
  have : integral_polynomial_hypothesis.tagged_matrix_inverse_separation_condition := by apply vector_submodule_of_matrix.weighted_monomial_mem <;> with_reducible assumption
  have : bounded_product_of_adjoint_comparison := by apply vector_submodule_of_matrix.minpoly_bound_of_valuation <;> with_reducible assumption
  have : adjoint_centralizer_inclusions := by apply vector_submodule_of_matrix.valuation_of_lie_reduction <;> with_reducible assumption
  have : modular_matrix_condition_3 := by apply vector_submodule_of_matrix.proj_comp_smul_add <;> with_reducible assumption
  have : theta_uniformization_of_tensor_stabilizers := by apply level_subgroup.valuation_bound_of_admissible_height <;> with_reducible assumption
  have : bounded_padic_conjugation_separation := by apply fin_orthonormal_basis.valuation_comparison_of_local_bound <;> with_reducible assumption
  have : Ext S → number_field_valuation_bound_9 S := by apply B.prime_condition_of_extension_1 <;> with_reducible assumption
  have : valuation_condition_of_ext S := by apply B.valuation_condition_of_degree_bounds <;> with_reducible assumption
  have : place_condition_of_ext_and_valuation S := by apply B.valuation_condition_of_local_tests <;> with_reducible assumption
  have : valuation_and_frame_transfer S := by apply coordinate_norm_bound_1.level_correspondence_compatibility_1 <;> with_reducible assumption
  have : continuous_measure_condition_2 S := by apply fin_orthonormal_basis.mem_of_iterate_smul_relation <;> with_reducible assumption
  have : subgroup_polynomial_list_bounds_of_valuations S := by apply level_subgroup.even_theta_relation_estimate <;> with_reducible assumption
  have : scalar_extension_of_polynomial_complexity S := by apply level_subgroup.van_200 <;> with_reducible assumption
  have : number_field_valuation_compatibility_2 S := by apply coordinate_norm_bound_1.differential_elimination_bound <;> with_reducible assumption
  have : integral_polynomial_hypothesis.finite_variable_polynomial_coefficient_condition S := by apply coordinate_norm_bound_1.intertwine_and_conjugate_hom <;> with_reducible assumption
  have : integral_polynomial_hypothesis.integral_differential_of_valuation_hypotheses S := by apply coordinate_norm_bound_1.canonical_theta_relation <;> with_reducible assumption
  apply polynomial_matrix_induction_step S <;> with_reducible assumption
end finite_scale_index.indexed_polynomial_row.box_parametrization_principle
