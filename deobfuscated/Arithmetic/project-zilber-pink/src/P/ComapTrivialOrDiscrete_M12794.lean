import P.ExistsEqOfMixedMoments_M04887
import P.ValuationBoundOfFourTermRelation_M18263
import P.PrimeWindowOfMap_M07667
import P.MatrixFinitenessBound_M76973
import P.HasMatrixDerivativeAtRatio_M30424
import P.AnalyticFamilyDerivativeBound_M15482
import P.FgAdjoinAndIsTranscendenceBasis_M32404
import P.TransferOfAlgebraicIndependentImages_M46642
import P.AutomorphicCoordinateIdentitiesOfTm_M88141
import P.TwoSidedPhaseProductIdentity_M90598
import P.PolynomialAnalyticConditionHolds_M20099
import P.ExistsNonzeroIntegerSpecialization_M11746
import P.FiniteFamilyOfLowerBound_M09049

set_option autoImplicit false
namespace PolynomialMatrix_4
open SiegelGeometry PairedCoreConstructions

theorem analytic_number_field_condition_holds : analytic_number_field_condition_1 :=
  G.prime_window_of_map (coefficient_norm_of_paired_core ⟨⟩) (nondegenerate_matrix_conditions_of_core ⟨⟩) (dependence_and_separation_of_paired_core ⟨⟩) (siegel_continuity_of_paired_core ⟨⟩) (adjoint_triple_of_core ⟨⟩) (analytic_continuation_of_core_1 ⟨⟩) (analytic_finite_condition_of_core ⟨⟩)
    (scaled_corrections_mem_of_paired_core ⟨⟩)

theorem com_108 : J.FiniteSystemHypotheses :=
  ⟨top J.mem_witness_subsets_iff, analytic_number_field_condition_holds, P.automorphic_coordinate_identities_of_tm J.exists_eq_of_mixed_moments (E.is_term_congr_1 J.exists_eq_of_mixed_moments) E.analytic_polynomial_result, P.exists_ad_of_derivation, bounded_field_elements_2.exists_polynomial_relation_of_prime_power_window, P.analytic_polynomial_identity, C.finite_family_of_lower_bound, matrix_finiteness_bound,
    Q.polynomial_analytic_condition_holds, Q.polynomial_criterion_of_scaled_corrections (mv_polynomial_matrix_of_core ⟨⟩) (binary_map_property_of_paired_core ⟨⟩) (binary_polynomial_of_paired_core ⟨⟩) (uniform_valuative_of_paired_core ⟨⟩) (siegel_polynomial_condition_of_core ⟨⟩) (padic_isometric_action_of_paired_core ⟨⟩)
      (scaled_corrections_mem_of_paired_core ⟨⟩)⟩

theorem polynomial_and_dedekind_conditions_of_lifting : residue_model_polynomial_vector_condition := J.polynomial_system_of_valuation_bounds com_108

end PolynomialMatrix_4
