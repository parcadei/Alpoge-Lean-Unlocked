import P.NormKroneckerEqMul_M82567
import P.AnalyticBoundOfSum_M01297
import P.HomogeneousSystemOfIntegralExtension_M19001
import P.ExistsConjugatePreservingSubspace_M93998
import P.ExistsPrimeLeOfDerivativeDetNotMem_M93313
import P.OrthogonalTripotentDecomposition_M88866
import P.ExistsBoundedIntegerKernelGenerators_M77670
import P.AnalyticBoundOfHeightHypotheses_M79000
import P.PairedRepresentationBounds_M33191
import P.PowMulMemOfSpanMulLe_M31999
import P.AlgebraicIndependenceOfDenseImage_M75972
import P.ExistsCommonNumberField_M07358
import P.UniformMatrixEstimateOfArithmetic_M83979
import P.IsIntegralOfPrimeLocalTests_M63304
import P.ConjugateProjectorIntertwining_M18807
import P.ModularCoordinateMem_M73197
import P.ExistsFiniteFiberOffExceptionalSet_M59628
import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.AnalyticPolynomialOfLieHeight_M85809
import P.NormBoundOperatorAction_M92925
import P.PolynomialExpressionBoundMapOfMonomial_M41213
import P.ExistsGeneratorsWithCoordinateRatios_M60748
import P.Eval2SmulOfIsHomogeneous_M95478
import P.IsAlgebraicOfMulLeSpanPow_M97296
import P.AnalyticRelationOfHeight_M93815
import P.AffineLieEmbeddingOfFiltration_M14219
import P.FirstFactorRelationOfProduct_M84396
import P.WittFiltrationFinsetProd_M05083
import P.MemOrbitClosureOfMem_M29868
import P.ExistsVectorOfSmallRange_M20970
import P.HomogeneousVanishingBound_M94583
import P.ExistsQuarticDuplicationMatrix_M21137
import P.TendstoOfFlatValuationTransfer_M46635
import P.ValuationNatEqOneOfComapEq_M11733
import P.ValuationPolynomialEstimateOfFieldHypo_M50994
import P.EmbeddingWeightCriterion_M08808
import P.ExistsUniformEtaleBound_M69577
import P.SpanMulMono_M07087
import P.PolynomialExpressionBoundMapOfMonomial_M33266
import P.ExistsKernelVectorOrBoundedMultiplier_M64595
import P.TransferDerivationBounds_M59510
import P.AnalyticAtLinearApplyOfLocalSum_M83495
import P.ExistsBoundedEliminantOfInvariantFamil_M74086
import P.TrdegOfIndependentCoordinatePolynomial_M91825
import P.BracketQuadraticFormLe_M43661
import P.ExistsPullbackGraphSubgroup_M34613
import P.ValuationConditionOfHeights_M71212
import P.ExistsIntegralRegularRepresentation_M83219
import P.MapProductLeDegreeFiltration_M64675
import P.NormKroneckerEqMul_M86732
import P.ExistsNsmulMemLatticeSpan_M14452
import P.TendstoOfFlatValuationTransfer_M92134
import P.PolynomialBoundOfEmbeddingWeights_M43181

set_option autoImplicit false
set_option linter.unusedVariables false
namespace ArithmeticMatrix.point_direction_relation
open finite_scale_index
structure subgroup_domain_condition_1 : Prop where
theorem analytic_differential_of_subgroup (n : subgroup_domain_condition_1) : integral_polynomial_implication_and_descent :=
  ArithmeticMatrix.RationalBoxApproximation.exists_box_of_constructible embedding_weight_hypotheses
theorem polynomial_condition_of_modular_matrix (n : subgroup_domain_condition_1) : form_zero_locus_characterization :=
  ArithmeticMatrix.D.polynomial_bound_of_canonical_heights embedding_weight_hypotheses
theorem analytic_condition_of_modular_matrix (n : subgroup_domain_condition_1) : hypersurface_action_compatibility :=
  ArithmeticMatrix.D.height_bound_of_valuation_bounds embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (polynomial_condition_of_modular_matrix n)
theorem modular_of_matrix_condition (n : subgroup_domain_condition_1) : analytic_regularity_hypothesis_3 :=
  ArithmeticMatrix.L.analytic_of_height_hypotheses_1 embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n)
theorem degree_of_subgroup_domain (n : subgroup_domain_condition_1) : arithmetic_degree_compatibility :=
  ArithmeticMatrix.M.arithmetic_degree_of_hypotheses embedding_weight_hypotheses
theorem polynomial_relation_of_subgroup (n : subgroup_domain_condition_1) : valuation_condition_of_polynomial_system :=
  ArithmeticMatrix.observable_filtration_of_binary_height_bound.is_algebraic_of_mul_le_span_pow embedding_weight_hypotheses lie_height_hypotheses_hold (degree_of_subgroup_domain n)
theorem analytic_of_subgroup_domain (n : subgroup_domain_condition_1) : analytic_hypothesis_2 :=
  ArithmeticMatrix.exponential_coordinate_list.analytic_of_height_hypotheses embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n)
theorem height_of_subgroup_domain (n : subgroup_domain_condition_1) : arithmetic_height_compatibility :=
  ArithmeticMatrix.M.arithmetic_height_condition_of_compatibility embedding_weight_hypotheses lie_height_hypotheses_hold
theorem analytic_polynomial_of_subgroup (n : subgroup_domain_condition_1) : analytic_polynomial_condition_11 :=
  ArithmeticMatrix.exponential_coordinate_list.analytic_polynomial_of_lie_height_1 embedding_weight_hypotheses lie_height_hypotheses_hold (analytic_condition_of_modular_matrix n)
theorem polynomial_indices_of_subgroup (n : subgroup_domain_condition_1) : period_subspace_preimage_closed :=
  ArithmeticMatrix.valued_number_field_extension_property.integral_specialization_of_prime_condition embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (BasicData.polynomial_relation_of_paired_core_1 ⟨⟩) (BasicData.dependence_and_separation_of_paired_core ⟨⟩) (BasicData.analytic_independence_of_paired_core_1 ⟨⟩) (Sym_100.AnalyticCoordinates_1.exists_homogeneous_of_bounded_polynomial BasicRelations_2.homogeneous_system_of_integral_extension BasicRelations_2.exists_theta_mem_mul_with_smul_identity)
theorem arithmetic_polynomial_of_subgroup (n : subgroup_domain_condition_1) : infinite_place_polynomial_bound_1 :=
  is_admissible_matrix.PolynomialSpecialization_18.polynomial_bound_of_embedding_weights embedding_weight_hypotheses
theorem number_field_polynomial_bound_of_subgroup (n : subgroup_domain_condition_1) : infinite_place_height_bound :=
  ArithmeticMatrix.observable_filtration_of_binary_height_bound.arithmetic_weight_reduction embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n) (modular_of_matrix_condition n) (analytic_of_subgroup_domain n) (height_of_subgroup_domain n) (polynomial_indices_of_subgroup n) (arithmetic_polynomial_of_subgroup n)
theorem degree_condition_of_subgroup (n : subgroup_domain_condition_1) : arithmetic_polynomial_degree_condition_2 :=
  (polynomial_relation_of_subgroup n) (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (analytic_of_subgroup_domain n) (height_of_subgroup_domain n) (analytic_polynomial_of_subgroup n) (number_field_polynomial_bound_of_subgroup n)
theorem polynomial_condition_of_subgroup_domain (n : subgroup_domain_condition_1) : infinite_place_bound_condition_2 :=
  ArithmeticMatrix.observable_filtration_of_binary_height_bound.infinite_place_of_weight_and_height embedding_weight_hypotheses lie_height_hypotheses_hold (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (degree_of_subgroup_domain n) (degree_condition_of_subgroup n)
theorem analytic_matrix_of_subgroup (n : subgroup_domain_condition_1) : tagged_matrix_analytic_condition :=
  ArithmeticMatrix.S.analytic_matrix_of_fiber_hypotheses embedding_weight_hypotheses core_data_1
theorem intermediate_field_criterion_of_subgroup_domain (n : subgroup_domain_condition_1) : local_conjugate_weight_compatibility :=
  ArithmeticMatrix.ProjectionMatrix.valuation_criterion_for_integrality embedding_weight_hypotheses lie_height_hypotheses_hold (modular_of_matrix_condition n)
theorem height_bound_of_subgroup_domain (n : subgroup_domain_condition_1) : zilber_pink_height_bound_13 :=
  ArithmeticMatrix.S.algebraic_adjoin_of_dimension_gap 
theorem finite_submodule_of_subgroup_domain (n : subgroup_domain_condition_1) : intermediate_valuation_condition_2 :=
  ArithmeticMatrix.S.PrimeIdealEstimates.uniform_submodule_bounds 
theorem analytic_matrix_of_subgroup_domain (n : subgroup_domain_condition_1) : analytic_matrix_condition_4 :=
  ArithmeticMatrix.ZeroFreePolydisc.analytic_matrix_of_height_bound (BasicConstructions.analytic_ball_condition_of_paired_core ⟨⟩) (finite_submodule_of_subgroup_domain n) (height_bound_of_subgroup_domain n)
theorem even_theta_of_subgroup (n : subgroup_domain_condition_1) : even_theta_relations_condition_5 :=
  ArithmeticMatrix.ProjectiveVarieties_1.rel_index_bound_and_finite_cover embedding_weight_hypotheses lie_height_hypotheses_hold
theorem finite_matrix_of_subgroup_domain (n : subgroup_domain_condition_1) : infinite_place_condition :=
  ArithmeticMatrix.matrix_index_condition.analytic_estimate_of_local_identity (height_bound_of_subgroup_domain n) embedding_weight_hypotheses lie_height_hypotheses_hold
theorem intermediate_field_polynomial_of_domain (n : subgroup_domain_condition_1) : intermediate_field_polynomial_condition_5 :=
  ArithmeticMatrix.PolynomialSubstitution_15.den embedding_weight_hypotheses lie_height_hypotheses_hold (height_bound_of_subgroup_domain n)
theorem field_valuation_of_subgroup_domain (n : subgroup_domain_condition_1) : intermediate_field_valuation_condition_20 :=
  ArithmeticMatrix.PolynomialSubstitution_15.valuation_condition_of_heights embedding_weight_hypotheses lie_height_hypotheses_hold (height_bound_of_subgroup_domain n)
theorem real_bound_of_subgroup_domain (n : subgroup_domain_condition_1) : polynomial_relation_condition_15 :=
  ArithmeticMatrix.PolynomialSubstitution_15.imaginary_coordinates_transform embedding_weight_hypotheses (height_bound_of_subgroup_domain n)
theorem field_polynomial_of_subgroup_domain (n : subgroup_domain_condition_1) : archimedean_polynomial_condition :=
  ArithmeticMatrix.exponential_coordinate_list.arithmetic_polynomial_of_valuation embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n) (analytic_condition_of_modular_matrix n) (analytic_polynomial_of_subgroup n) (degree_of_subgroup_domain n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (intermediate_field_criterion_of_subgroup_domain n) (height_bound_of_subgroup_domain n) (analytic_matrix_of_subgroup_domain n) (intermediate_field_polynomial_of_domain n) (field_valuation_of_subgroup_domain n) (real_bound_of_subgroup_domain n)
theorem analytic_matrix_of_subgroup_domain_1 (n : subgroup_domain_condition_1) : analytic_matrix_condition_6 :=
  ArithmeticMatrix.Sc.analytic_matrix_of_field_criterion embedding_weight_hypotheses lie_height_hypotheses_hold (exponential_coordinate_list.analytic_action_of_algebraic_data embedding_weight_hypotheses) (polynomial_condition_of_modular_matrix n) (analytic_condition_of_modular_matrix n) (analytic_polynomial_of_subgroup n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (height_bound_of_subgroup_domain n) (even_theta_of_subgroup n) (intermediate_field_polynomial_of_domain n) (field_valuation_of_subgroup_domain n) (real_bound_of_subgroup_domain n) (analytic_matrix_of_subgroup_domain n) (analytic_matrix_of_subgroup n) (intermediate_field_criterion_of_subgroup_domain n)
theorem analytic_polynomial_of_subgroup_1 (n : subgroup_domain_condition_1) : even_theta_relations_of_bounds :=
  ArithmeticMatrix.coordinate_algebra_analytic_independence.algebraic_polynomial_of_lie_height embedding_weight_hypotheses lie_height_hypotheses_hold
theorem analytic_polynomial_of_subgroup_domain (n : subgroup_domain_condition_1) : uniform_finite_valuation_pair_cover :=
  ArithmeticMatrix.D.level_product_equiv embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1
theorem analytic_polynomial_condition_of_subgroup_domain (n : subgroup_domain_condition_1) : relation_witness_polynomial_condition :=
  ArithmeticMatrix.exponential_coordinate_list.analytic_polynomial_of_relation embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n)
theorem analytic_relation_of_subgroup_1 (n : subgroup_domain_condition_1) : polynomial_analytic_regularity :=
  ArithmeticMatrix.L.analytic_polynomial_of_lie_height embedding_weight_hypotheses lie_height_hypotheses_hold
theorem analytic_relation_of_subgroup (n : subgroup_domain_condition_1) : closure_of_points_with_constrained_ratios :=
  ArithmeticMatrix.observable_filtration_of_binary_height_bound.analytic_relation_of_height embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n)
theorem analytic_relation_of_subgroup_domain (n : subgroup_domain_condition_1) : analytic_polynomial_hypothesis_9 :=
  ArithmeticMatrix.coordinate_algebra_analytic_independence.level_compatibility_of_galois_comparison embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1
theorem algebraic_condition_of_subgroup (n : subgroup_domain_condition_1) : ∀ S, even_theta_bound S :=
  fun S => ArithmeticMatrix.coordinate_algebra_analytic_independence.algebraic_condition_of_theta embedding_weight_hypotheses core_data_1 S
theorem algebra_condition_of_subgroup_domain (n : subgroup_domain_condition_1) : ∀ S, even_theta_relations_hold S :=
  fun S => (analytic_polynomial_of_subgroup_1 n) core_data_1.conj (analytic_condition_of_modular_matrix n) (analytic_polynomial_of_subgroup_domain n) (modular_of_matrix_condition n) (analytic_of_subgroup_domain n) (analytic_polynomial_condition_of_subgroup_domain n) (analytic_relation_of_subgroup_1 n) (degree_of_subgroup_domain n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (analytic_relation_of_subgroup n) (analytic_relation_of_subgroup_domain n) S ((algebraic_condition_of_subgroup n) S)
theorem intermediate_field_of_subgroup (n : subgroup_domain_condition_1) : subgroup_domain_condition :=
  (analytic_differential_of_subgroup n) lie_height_hypotheses_hold.base (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (polynomial_condition_of_subgroup_domain n) (analytic_matrix_of_subgroup n) (intermediate_field_criterion_of_subgroup_domain n) (height_bound_of_subgroup_domain n) (analytic_matrix_of_subgroup_domain n) (even_theta_of_subgroup n) (finite_matrix_of_subgroup_domain n) (field_polynomial_of_subgroup_domain n) (analytic_matrix_of_subgroup_domain_1 n) (algebra_condition_of_subgroup_domain n)
theorem analytic_polynomial_bound_of_subgroup (n : subgroup_domain_condition_1) : correspondence_growth_of_chart_regularity :=
  ArithmeticMatrix.algebraic_independence_of_dense_image 
theorem bounded_hypersurface_of_subgroup (n : subgroup_domain_condition_1) : bounded_hypersurface_condition_2 :=
  ArithmeticMatrix.exists_quartic_duplication_matrix embedding_weight_hypotheses.G embedding_weight_hypotheses.k
theorem differential_bound_of_subgroup (n : subgroup_domain_condition_1) : analytic_coordinate_field_condition :=
  ArithmeticMatrix.over_comap embedding_weight_hypotheses.G embedding_weight_hypotheses.k
theorem analytic_polynomial_relation_of_subgroup (n : subgroup_domain_condition_1) : analytic_substitution_condition_1 :=
  ArithmeticMatrix.analytic_subfield_of_small_coordinates embedding_weight_hypotheses (BasicConstructions.canonical_heights_of_paired_core_1 ⟨⟩)
theorem modular_condition_of_subgroup_domain (n : subgroup_domain_condition_1) : uniform_second_coordinate_uniqueness :=
  ArithmeticMatrix.L.module_condition_of_polynomial_relation embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n)
theorem polynomial_differential_of_subgroup (n : subgroup_domain_condition_1) : polynomial_differentiability_condition_2 :=
  ArithmeticMatrix.analytic_polynomial_compatibility embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n) (analytic_of_subgroup_domain n) (degree_of_subgroup_domain n)
theorem filtration_integrable_of_subgroup (n : subgroup_domain_condition_1) : filtration_integrability_condition_1 :=
  ArithmeticMatrix.T.exists_rescaled_parameter_bounds embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (modular_of_matrix_condition n)
theorem finite_index_of_subgroup_domain (n : subgroup_domain_condition_1) : theta_uniformity :=
  ArithmeticMatrix.T.arithmetic_of_filtration_integrability embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (modular_of_matrix_condition n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (analytic_relation_of_subgroup n) (filtration_integrable_of_subgroup n)
theorem analytic_bound_of_subgroup (n : subgroup_domain_condition_1) : dyadic_bound_prod_subadditivity :=
  ArithmeticMatrix.L.analytic_bound_of_weights embedding_weight_hypotheses (polynomial_condition_of_modular_matrix n)
theorem metric_bound_of_subgroup_domain (n : subgroup_domain_condition_1) : indexed_infinite_place_condition_1 :=
  ArithmeticMatrix.A.finite_metric_bound_of_embedding_hypotheses embedding_weight_hypotheses lie_height_hypotheses_hold o.atlas o.en (modular_of_matrix_condition n) (analytic_polynomial_condition_of_subgroup_domain n) (analytic_bound_of_subgroup n)
theorem valuation_of_subgroup (n : subgroup_domain_condition_1) : global_valuation_condition_6 :=
  ArithmeticMatrix.G.analytic_bound_of_height_hypotheses embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (A.analytic_bound_of_sum lie_height_hypotheses_hold) (polynomial_condition_of_modular_matrix n) o.atlas o.analytic_extension_theorem (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (analytic_of_subgroup_domain n) (analytic_polynomial_condition_of_subgroup_domain n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (polynomial_condition_of_subgroup_domain n) (finite_index_of_subgroup_domain n) (metric_bound_of_subgroup_domain n)
theorem field_extension_of_subgroup_domain (n : subgroup_domain_condition_1) : least_period_space_of_closed_set :=
  (polynomial_differential_of_subgroup n) (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (analytic_polynomial_condition_of_subgroup_domain n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (polynomial_condition_of_subgroup_domain n) (valuation_of_subgroup n)
theorem log_bound_of_subgroup_domain (n : subgroup_domain_condition_1) : segment_estimate_of_transverse_separation :=
  ArithmeticMatrix.M.exists_generators_with_coordinate_ratios 
theorem module_condition_of_subgroup_domain (n : subgroup_domain_condition_1) : lie_relation_dimension_compatibility :=
  ArithmeticMatrix.polynomial_bound_of_height_data embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (polynomial_condition_of_modular_matrix n) (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (modular_condition_of_subgroup_domain n) (log_bound_of_subgroup_domain n) (degree_of_subgroup_domain n) (analytic_relation_of_subgroup_domain n) (finite_index_of_subgroup_domain n) (polynomial_condition_of_subgroup_domain n) (degree_condition_of_subgroup n)
theorem analytic_polynomial_growth_of_subgroup (n : subgroup_domain_condition_1) : analytic_coordinate_bound_1 :=
  (analytic_polynomial_relation_of_subgroup n) (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (modular_condition_of_subgroup_domain n) (degree_condition_of_subgroup n) (polynomial_condition_of_subgroup_domain n) (field_extension_of_subgroup_domain n) (module_condition_of_subgroup_domain n)
theorem analytic_polynomial_estimate_of_subgroup (n : subgroup_domain_condition_1) : analytic_relation_of_even_theta_bounds :=
  ArithmeticMatrix.conjugate_order_of_bounded_features embedding_weight_hypotheses lie_height_hypotheses_hold (BasicConstructions.fiber_condition_of_paired_core ⟨⟩) (BasicConstructions.modular_matrix_condition_of_paired_core ⟨⟩)
theorem analytic_polynomial_control_of_subgroup (n : subgroup_domain_condition_1) : uniform_galois_correspondence_growth :=
  (analytic_polynomial_estimate_of_subgroup n) core_data_1.conj (analytic_condition_of_modular_matrix n) (analytic_polynomial_of_subgroup_domain n) (modular_of_matrix_condition n) (analytic_relation_of_subgroup_1 n) (modular_condition_of_subgroup_domain n) (degree_condition_of_subgroup n) (algebraic_condition_of_subgroup n) (module_condition_of_subgroup_domain n)
theorem analytic_polynomial_condition_of_subgroup (n : subgroup_domain_condition_1) : chart_regularity_of_extension_and_degree :=
  ArithmeticMatrix.coordinate_algebra_analytic_independence.affine_lie_embedding_of_filtration embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1
theorem analytic_polynomial_criterion_of_subgroup (n : subgroup_domain_condition_1) : chart_matrix_regularity :=
  (analytic_polynomial_condition_of_subgroup n) (modular_of_matrix_condition n) (log_bound_of_subgroup_domain n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n)
theorem intermediate_field_bound_of_subgroup (n : subgroup_domain_condition_1) : correspondence_growth_condition :=
  (analytic_polynomial_bound_of_subgroup n) (bounded_hypersurface_of_subgroup n) (differential_bound_of_subgroup n) (analytic_polynomial_growth_of_subgroup n) (analytic_polynomial_control_of_subgroup n) (analytic_polynomial_criterion_of_subgroup n)
theorem finite_matrix_bound_of_subgroup_domain (n : subgroup_domain_condition_1) : finite_cover_by_compatible_pairs :=
  ArithmeticMatrix.D.matrix_condition_of_fiber_hypotheses embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1
theorem matrix_index_of_subgroup_domain (n : subgroup_domain_condition_1) : valuation_extension_finite_matrix_condition :=
  ArithmeticMatrix.D.matrix_condition_of_embedding_and_fiber embedding_weight_hypotheses core_data_1
theorem polynomial_relation_of_subgroup_domain (n : subgroup_domain_condition_1) : infinite_place_polynomial_bound :=
  ArithmeticMatrix.J.polynomial_of_finite_matrix_bound embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (analytic_of_subgroup_domain n) (finite_matrix_bound_of_subgroup_domain n) (matrix_index_of_subgroup_domain n)
theorem submodule_of_subgroup_domain (n : subgroup_domain_condition_1) : valued_extension_condition_7 :=
  ArithmeticMatrix.D.embedding_comparison_of_general_type core_data_1
theorem arithmetic_polynomial_of_subgroup_domain (n : subgroup_domain_condition_1) : arithmetic_degree_bound_at_level :=
  ArithmeticMatrix.J.polynomial_estimate_of_arithmetic_compatibility embedding_weight_hypotheses lie_height_hypotheses_hold (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (analytic_of_subgroup_domain n) (analytic_polynomial_condition_of_subgroup_domain n) (degree_of_subgroup_domain n) (metric_bound_of_subgroup_domain n) (degree_condition_of_subgroup n)
theorem polynomial_relation_of_subgroup_1 (n : subgroup_domain_condition_1) : analytic_coordinate_hypothesis :=
  ArithmeticMatrix.N.polynomial_identity_of_analytic_hypothesis embedding_weight_hypotheses lie_height_hypotheses_hold (modular_of_matrix_condition n) (analytic_of_subgroup_domain n)
theorem field_descent_of_subgroup (n : subgroup_domain_condition_1) : infinite_place_coefficient_bound :=
  ((polynomial_relation_of_subgroup_domain n) (submodule_of_subgroup_domain n) (analytic_condition_of_modular_matrix n) (analytic_polynomial_of_subgroup_domain n) (modular_of_matrix_condition n) (analytic_polynomial_condition_of_subgroup_domain n) (degree_of_subgroup_domain n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (filtration_integrable_of_subgroup n) (arithmetic_polynomial_of_subgroup_domain n) (polynomial_relation_of_subgroup_1 n)).2
theorem arithmetic_polynomial_relation_of_subgroup (n : subgroup_domain_condition_1) : arithmetic_coefficient_bound_at_level :=
  ArithmeticMatrix.ConjugateIntegralOrder.polynomial_estimate_of_embedding_weights embedding_weight_hypotheses (BasicData.field_condition_of_paired_core ⟨⟩) (by first | with_reducible exact BasicConstructions.dedekind_valuation_of_paired_core ⟨⟩ | with_reducible exact BasicData.dedekind_valuation_compatibility ⟨⟩) (BasicConstructions.correspondence_valuation_bound ⟨⟩) (BasicData.analytic_polynomial_of_paired_core_3 ⟨⟩) (BasicData.dedekind_ideal_of_paired_core_1 ⟨⟩) (BasicData.matrix_abs_bound_of_paired_core ⟨⟩) (by first | with_reducible exact BasicConstructions.dedekind_arithmetic_of_paired_core_2 ⟨⟩ | with_reducible exact BasicData.dedekind_arithmetic_of_paired_core_1 ⟨⟩) (BasicData.number_field_of_paired_core ⟨⟩) (BasicData.finite_matrix_of_paired_core ⟨⟩)
theorem valuation_bound_of_subgroup_domain (n : subgroup_domain_condition_1) : level_orbit_membership_transfer :=
  ArithmeticMatrix.ConjugateIntegralOrder.exists_period_growth_index embedding_weight_hypotheses lie_height_hypotheses_hold o.norm_kronecker_eq_mul o.homogeneous_relation_of_graded_vanishing
theorem arithmetic_polynomial_bound_of_subgroup (n : subgroup_domain_condition_1) : indexed_regular_condition :=
  ArithmeticMatrix.matrix_filter_of_arithmetic_compatibility embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix n) (analytic_condition_of_modular_matrix n) (modular_of_matrix_condition n) (analytic_bound_of_subgroup n) (height_of_subgroup_domain n) (degree_of_subgroup_domain n) (degree_condition_of_subgroup n)
theorem finite_set_condition_of_subgroup (n : subgroup_domain_condition_1) : arithmetic_height_bound_at_level :=
  ((polynomial_relation_of_subgroup_domain n) (submodule_of_subgroup_domain n) (analytic_condition_of_modular_matrix n) (analytic_polynomial_of_subgroup_domain n) (modular_of_matrix_condition n) (analytic_polynomial_condition_of_subgroup_domain n) (degree_of_subgroup_domain n) (height_of_subgroup_domain n) (degree_condition_of_subgroup n) (filtration_integrable_of_subgroup n) (arithmetic_polynomial_of_subgroup_domain n) (polynomial_relation_of_subgroup_1 n)).1
theorem local_valuation_of_subgroup (n : subgroup_domain_condition_1) : R.theta_valuation_of_lie_and_matrix_hypotheses :=
  ArithmeticMatrix.R.C.number_field_condition_of_orbit_comparison 
theorem local_valuation_bound_of_subgroup (n : subgroup_domain_condition_1) : R.number_field_valuation_condition_20 :=
  ArithmeticMatrix.R.C.arithmetic_reduction_of_trace_nondegeneracy (BasicConstructions.polynomial_scalar_extension_of_core ⟨⟩) (BasicConstructions.valuation_scalar_extension_of_core ⟨⟩) (BasicConstructions.scalar_extension_field_of_core ⟨⟩) (BasicConstructions.weighted_valuation_of_core ⟨⟩) (BasicConstructions.valuation_compatibility_of_paired_core ⟨⟩) (BasicConstructions.prime_field_of_paired_core_1 ⟨⟩) (BasicConstructions.intermediate_field_of_paired_core_1 ⟨⟩) (BasicConstructions.modular_condition_of_paired_core ⟨⟩) (BasicConstructions.lie_trace_nondegenerate_of_core ⟨⟩)
theorem valuation_bound_of_subgroup (n : subgroup_domain_condition_1) : number_field_valuation_condition_12 :=
  ArithmeticMatrix.MatrixOrder_1.valuation_of_polynomial_analyticity (BasicConstructions.integer_exponents_of_paired_core ⟨⟩) (BasicConstructions.fiber_index_of_paired_core ⟨⟩) (BasicConstructions.polynomial_analyticity_of_paired_core ⟨⟩)
theorem local_valuation_condition_of_subgroup (n : subgroup_domain_condition_1) : R.number_field_valuation_condition_169 :=
  ArithmeticMatrix.R.valuation_polynomial_estimate_of_field_hypotheses (BasicConstructions.matrix_growth_of_paired_core ⟨⟩) (BasicConstructions.radius_degree_of_paired_core ⟨⟩) (BasicConstructions.modular_condition_of_paired_core ⟨⟩) (by first | with_reducible exact BasicConstructions.valuative_field_theorem ⟨⟩ | with_reducible exact BasicConstructions.valuative_field_of_core ⟨⟩) (BasicConstructions.polynomial_property_of_core ⟨⟩) (by first | with_reducible exact BasicConstructions.valuation_extension_of_paired_core_4 ⟨⟩ | with_reducible exact BasicConstructions.valuation_extension_of_core_2 ⟨⟩) (BasicConstructions.prime_field_of_core ⟨⟩) (BasicConstructions.valuation_extension_hypothesis_of_paired_core ⟨⟩) (BasicConstructions.weighted_degree_of_paired_core_2 ⟨⟩) (BasicConstructions.valuation_polynomial_of_paired_core ⟨⟩) (BasicConstructions.norm_group_of_paired_core ⟨⟩) (BasicConstructions.finite_condition_of_paired_core ⟨⟩) (BasicConstructions.differential_extension_of_paired_core_1 ⟨⟩)
theorem local_polynomial_differential_of_subgroup (n : subgroup_domain_condition_1) : R.polynomial_differentiability_condition_2 :=
  ArithmeticMatrix.R.analytic_polynomial_compatibility (BasicConstructions.canonical_heights_of_paired_core_1 ⟨⟩) (BasicConstructions.polynomial_continuity_of_paired_core_1 ⟨⟩) (BasicConstructions.lie_normalizer_reduction_of_paired_core ⟨⟩) (BasicConstructions.field_valuation_of_paired_core_1 ⟨⟩) (BasicConstructions.differential_extension_of_paired_core_1 ⟨⟩) (BasicConstructions.analytic_derivative_of_paired_core_2 ⟨⟩) (BasicConstructions.differentiability_of_paired_core_1 ⟨⟩) (BasicConstructions.local_valuation_condition_of_paired_core ⟨⟩) (BasicConstructions.subgroup_polynomial_of_paired_core ⟨⟩) (BasicConstructions.minor_function_space_of_paired_core_1 ⟨⟩) (by first | with_reducible exact BasicConstructions.analytic_differential_of_paired_core_1 ⟨⟩ | with_reducible exact BasicData.core_differential_hypothesis ⟨⟩) (BasicConstructions.finite_lie_matrix_condition_of_paired_core ⟨⟩) (by first | with_reducible exact BasicConstructions.analytic_subgroup_of_paired_core ⟨⟩ | with_reducible exact BasicData.analytic_weighted_degree_of_paired_core ⟨⟩) (BasicConstructions.even_theta_of_core ⟨⟩) (BasicConstructions.prime_power_residue_of_paired_core_1 ⟨⟩) (by first | with_reducible exact BasicConstructions.polynomial_relation_of_core_2 ⟨⟩ | with_reducible exact BasicData.polynomial_relation_of_embedding_weights ⟨⟩) (by first | with_reducible exact BasicConstructions.analytic_matrix_condition_of_paired_core_2 ⟨⟩ | with_reducible exact BasicConstructions.analytic_matrix_condition_of_paired_core ⟨⟩ | with_reducible exact BasicData.analytic_matrix_of_core_2 ⟨⟩) (BasicConstructions.uniform_transform_bound_of_paired_core ⟨⟩)
theorem prime_indices_of_subgroup (n : subgroup_domain_condition_1) : finite_place_condition_10 :=
  ArithmeticMatrix.MatrixOrder_1.prime_bound_of_trace_nondegeneracy (BasicConstructions.lie_trace_nondegenerate_of_core ⟨⟩)
theorem intermediate_field_polynomial_of_subgroup (n : subgroup_domain_condition_1) : R.intermediate_field_polynomial_condition_15 :=
  (local_polynomial_differential_of_subgroup n) (prime_indices_of_subgroup n)
theorem canonical_heights_of_subgroup (n : subgroup_domain_condition_1) : R.CanonicalHeights_1 :=
  (local_valuation_condition_of_subgroup n) (intermediate_field_polynomial_of_subgroup n)
theorem polynomial_method_of_subgroup (n : subgroup_domain_condition_1) : R.polynomial_method_condition :=
  (local_valuation_bound_of_subgroup n) embedding_weight_hypotheses.wt o.correspondence_growth_of_paired_core (valuation_bound_of_subgroup n) (canonical_heights_of_subgroup n)
theorem coordinate_neighborhood_true_of_subgroup (n : subgroup_domain_condition_1) : R.coordinate_neighborhood true :=
  ArithmeticMatrix.R.coordinate_neighborhood_of_valuation (BasicData.finite_variable_family_of_paired_core ⟨⟩) (BasicConstructions.tensor_lattice_of_paired_core ⟨⟩) (BasicConstructions.valuation_extension_of_paired_core_2 ⟨⟩) (BasicConstructions.continuous_measure_of_core_1 ⟨⟩) (BasicConstructions.arithmetic_valuation_of_paired_core_1 ⟨⟩)
theorem local_analytic_polynomial_of_subgroup (n : subgroup_domain_condition_1) : R.analytic_system_condition :=
  ArithmeticMatrix.R.span_mul_mono (BasicConstructions.scale_valuation_extension_of_paired_core ⟨⟩) (BasicConstructions.polynomial_condition_of_paired_core_2 ⟨⟩) (BasicConstructions.finite_field_condition_of_paired_core_1 ⟨⟩)
theorem valuation_growth_of_subgroup (n : subgroup_domain_condition_1) : R.tagged_matrix_uniform_bound :=
  ArithmeticMatrix.R.stable_field_bound (BasicConstructions.valuation_extension_of_paired_core_2 ⟨⟩) (BasicConstructions.polynomial_condition_of_paired_core_3 ⟨⟩) (BasicConstructions.continuous_measure_of_core_1 ⟨⟩) (BasicConstructions.valuative_polynomial_of_core ⟨⟩) (BasicConstructions.valuation_mv_polynomial_of_core ⟨⟩) (BasicConstructions.algebra_valuation_of_paired_core ⟨⟩)
theorem coordinate_neighborhood_false_of_subgroup (n : subgroup_domain_condition_1) : R.coordinate_neighborhood false :=
  (local_analytic_polynomial_of_subgroup n) embedding_weight_hypotheses.wt embedding_weight_hypotheses.h0 (valuation_growth_of_subgroup n)
theorem field_condition_of_admissible_theta (n : subgroup_domain_condition_1) : ∀ S, is_admissible_theta_system S → even_theta_relation_condition_1 S :=
  fun S e => (local_valuation_of_subgroup n) embedding_weight_hypotheses.wt (polynomial_method_of_subgroup n) (coordinate_neighborhood_true_of_subgroup n) (coordinate_neighborhood_false_of_subgroup n) S (o.operator_relations_of_anticommutation S) (o.cont_diff_at_transformed_operator S) e
theorem arithmetic_valuation_of_subgroup (n : subgroup_domain_condition_1) : even_theta_condition_of_theta_field :=
  ArithmeticMatrix.R.induced_specialization.valuation_condition_of_embedding_weights embedding_weight_hypotheses (BasicConstructions.valuation_extension_condition_of_paired_core_1 ⟨⟩) (BasicConstructions.constraint_indicator_of_paired_core ⟨⟩) o.prime_dvd_discr_of_nontrivial_inertia
theorem field_bound_of_subgroup_domain (n : subgroup_domain_condition_1) : field_height_constant_le_finrank_sq_add_sum :=
  ArithmeticMatrix.SubexponentialWeightedAction.intermediate_field_of_embedding_weights embedding_weight_hypotheses
theorem field_condition_of_subgroup (n : subgroup_domain_condition_1) : ∀ S, even_theta_relations_condition_6 S :=
  fun S => (arithmetic_valuation_of_subgroup n) o.analytic_invariant_function_property o.plus o.norm_kronecker_eq_mul o.exists_independent_descent o.homogeneous_relation_of_graded_vanishing (field_bound_of_subgroup_domain n) S
theorem field_extension_of_subgroup (n : subgroup_domain_condition_1) : even_theta_compatibility_of_relation_conditions :=
  ArithmeticMatrix.SubexponentialWeightedAction.embedding_weight_criterion embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (BasicConstructions.constraint_indicator_of_paired_core ⟨⟩)
theorem field_condition_of_admissible_theta_1 (n : subgroup_domain_condition_1) : ∀ S, is_admissible_theta_system S → even_theta_height_alternative S :=
  fun S e => (field_extension_of_subgroup n) lie_height_hypotheses_hold.red lie_height_hypotheses_hold.exists_quadratic_lattice_bound core_data_1.conj core_data_1.m0 core_data_1.k core_data_1.exists_algebraic_specialization_unit core_data_1.t1 o.t2 o.matrix_submodule_bound_combined o.integral_base_of_positive_level o.valuation_of_lie_reduction_1 core_data_1.cont_diff_at_smul_fderiv_apply core_data_1.polynomial_analyticity_of_continuity (field_bound_of_subgroup_domain n) S ((field_condition_of_admissible_theta n) S e) ((field_condition_of_subgroup n) S)
theorem intermediate_field_of_admissible_theta (n : subgroup_domain_condition_1) : ∀ S, is_admissible_theta_system S → theta_degree_condition_1 S :=
  fun S e => ArithmeticMatrix.ConjugateIntegralOrder.theta_field_of_field_conditions embedding_weight_hypotheses lie_height_hypotheses_hold o.valuation_bound_of_eight_le o.field_condition_of_finite_system (arithmetic_polynomial_relation_of_subgroup n) (valuation_bound_of_subgroup_domain n) (degree_of_subgroup_domain n) (arithmetic_polynomial_bound_of_subgroup n) (finite_set_condition_of_subgroup n) S ((algebraic_condition_of_subgroup n) S) ((algebra_condition_of_subgroup_domain n) S) ((field_condition_of_admissible_theta n) S e) ((field_condition_of_subgroup n) S) ((field_condition_of_admissible_theta_1 n) S e) (o.complex_of_rooted_direction_system S e)
theorem intermediate_field_of_admissible_theta_1 (n : subgroup_domain_condition_1) : ∀ S, is_admissible_theta_system S → even_theta_generation S :=
  fun S e => (intermediate_field_bound_of_subgroup n) (degree_of_subgroup_domain n) (degree_condition_of_subgroup n) (field_extension_of_subgroup_domain n) (field_descent_of_subgroup n) S ((algebra_condition_of_subgroup_domain n) S) ((intermediate_field_of_admissible_theta n) S e)
theorem intermediate_field_criterion_of_subgroup (n : subgroup_domain_condition_1) : matrix_differential_of_admissible_theta_system :=
  fun h => h.elim fun S e => (intermediate_field_of_subgroup n) (degree_of_subgroup_domain n) (degree_condition_of_subgroup n) ⟨S, (intermediate_field_of_admissible_theta_1 n) S e⟩
theorem complex_matrix_condition_of_subgroup (n : subgroup_domain_condition_1) : matrix_differential_to_finite_scale_index :=
  ArithmeticMatrix.C.complex_matrix_condition_15 
theorem intermediate_field_of_atlas : matrix_differential_of_admissible_theta_system := intermediate_field_criterion_of_subgroup ⟨⟩
theorem admissible_matrix_height_bound_and_comparison (h : ∀ S, is_admissible_theta_system S) : matrix_differential_hypothesis_1 := (BasicConstructions.valuative_matrix_of_paired_core ⟨⟩).elim fun S => intermediate_field_of_atlas ⟨S, h S⟩
end ArithmeticMatrix.point_direction_relation
