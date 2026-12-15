import P.ExistsGaloisExtensionOfSolution_M52018
import P.ProjectionAddOfDisjoint_M00032
import P.ExistsRingMapsWithNilpotentImages_M62718
import P.NormSqMulPowLeSumOfSquares_M29378
import P.PadicSubfieldTransport_M28099
import P.SliceIntersectionDimensionBound_M28747
import P.CartierOfMonomialFormula_M67338
import P.NormalizedLieMatrixBound_M22185
import P.EvalWeightedHomogeneousScale_M49804
import P.TransferInvariantValuationPredicate_M21118
import P.SpecializationGeneratorIdentities_M03007
import P.MatrixActionMemOfMapsLe_M11647
import P.ExistsQuarticDuplicationMatrix_M46841
import P.FinrankAdjoinLeCardOfGaloisLabels_M78235
import P.ExistsChartForParameterFiber_M45964
import P.ThetaBoundSq_M57170

set_option autoImplicit false
namespace PolynomialMatrix_4.GeometricAuxiliaryHypotheses
open SiegelGeometry PairedCoreConstructions

theorem core_property_4 : X.core_hypothesis_3 := X.core_of_analytic_polynomial_hypotheses projection_sum_smul_eq_self analytic_number_field_condition_holds PolynomialMatrix_4.polynomial_and_dedekind_conditions_of_lifting

theorem arithmetic_analytic_property : number_field_analytic_bound :=
  have c := P.scaled_ratio_mem_valuation_subring J.exists_eq_of_mixed_moments
  com_108.arithmetic_analytic_property J.exists_eq_of_mixed_moments com_108.analytic_of_ideal_and_list (com_108.aev_100 J.exists_eq_of_mixed_moments c com_108.analytic_of_ideal_and_list (P.analytic_polynomial_of_matrix_bounds_1 J.exists_eq_of_mixed_moments c P.analytic_polynomial_condition_holds_4 com_108.analytic_of_ideal_and_list)) (com_108.is_algebraic_of_countable_orbit_1 J.exists_eq_of_mixed_moments c com_108.analytic_of_ideal_and_list)

theorem polynomial_core_of_finite_scale : genus_bound_core_condition :=
  have b := U.mv_polynomial_degree_bound_1.eval_sum_elim_eq_algebra_map_mul (nondegenerate_matrix_conditions_of_core ⟨⟩)
  have g := U.product_locus_dimension_bound_1.cartier_of_monomial_formula projection_sum_smul_eq_self b
  have l := U.multivariate_polynomial_condition_14.reindex_bounded_family projection_sum_smul_eq_self (lie_comparison_of_paired_core ⟨⟩) (siegel_matrix_condition_1 ⟨⟩) (siegel_polynomial_degree_bound ⟨⟩) (siegel_polynomial_elimination ⟨⟩) U.intermediate_field_valuation_bound_6.statement_proved_2
  U.top
    (U.arithmetic_family_specialization_condition.theta_level_polynomial_estimate projection_sum_smul_eq_self (siegel_polynomial_condition_of_core ⟨⟩) b (U.SubobjectUltraproduct.padic_subfield_transport (exponential_coordinates_of_paired_core ⟨⟩) (padic_comparison_of_core ⟨⟩) (polynomial_continuity_of_core_1 ⟨⟩) (mv_polynomial_matrix_of_core ⟨⟩) b)
      (U.LieBlockProjection.directional_quadratic_estimate_1 projection_sum_smul_eq_self (exponential_coordinates_of_paired_core ⟨⟩) (siegel_polynomial_condition_of_core ⟨⟩) b) g
      (U.polynomial_degree_condition_11.normalized_lie_matrix_bound (complex_norm_condition_of_paired_core ⟨⟩) (finite_field_condition_of_paired_core_2 ⟨⟩) (siegel_finiteness_of_paired_core ⟨⟩) (uniform_valuative_of_paired_core ⟨⟩)))
    l (U.polynomial_identity_condition_1.homogeneous_elimination_of_weighted_matrix projection_sum_smul_eq_self b g U.growth_subalgebra.transfer_invariant_valuation_predicate U.intermediate_field_valuation_bound_6.statement_proved_2)
    (U.mv_polynomial_elimination_condition.reindex_bounded_family projection_sum_smul_eq_self (lie_comparison_of_paired_core ⟨⟩) (siegel_matrix_condition_1 ⟨⟩) (siegel_polynomial_degree_bound ⟨⟩) (siegel_polynomial_elimination ⟨⟩) U.growth_subalgebra.transfer_invariant_valuation_predicate U.intermediate_field_valuation_bound_6.statement_proved_2 l) (U.arithmetic_family_polynomial_lifting.trace_sum_mul_of_commute J.mem_witness_subsets_iff projection_sum_smul_eq_self)
    (U.theta_level_of_functional_equation projection_sum_smul_eq_self J.mem_witness_subsets_iff analytic_number_field_condition_holds polynomial_matrix_analytic_property arithmetic_analytic_property polynomial_matrix_differentiability com_108.lie_102 (finite_place_chordal_distance_properties.analytic_condition_of_frame J.exists_bounded_generating_system matrix_finiteness_bound)
      (com_108.eqn (weighted_degree_of_paired_core_1 ⟨⟩) com_108.cut) J.height_comparison_of_auxiliary_hypotheses (finite_place_chordal_distance_properties.analytic_number_field_of_frame J.exists_bounded_generating_system))

end PolynomialMatrix_4.GeometricAuxiliaryHypotheses
