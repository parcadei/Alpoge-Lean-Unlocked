import P.PairedCoreHypotheses_M18220
import P.OfLocalJacobianCriterion_M88530
import P.ComplexMatrixReductionConsequences_M12040
import P.ProjectionSumSmulEqSelf_M82450
import P.PolynomialMatrixDifferentiability_M75275
import P.PolynomialMatrixAnalyticProperty_M78907
import P.ArithmeticRelationOfHeightHypotheses_M74978
import P.PeriodMatrixEstimate_M60716
import P.ExistsRescaledParameterBounds_M99712
import P.CommutingSpanInvolutionBound_M22096

set_option autoImplicit false
namespace PolynomialMatrix_4.J
open SiegelGeometry PairedCoreConstructions

theorem exists_bounded_generating_system : finite_place_chordal_distance_properties.Frame :=
  ⟨coefficient_norm_of_paired_core ⟨⟩, nondegenerate_matrix_conditions_of_core ⟨⟩, period_coordinates_of_paired ⟨⟩, exponential_coordinates_of_paired_core ⟨⟩, lie_trace_nondegeneracy_of_paired_core ⟨⟩, polynomial_continuity_of_core ⟨⟩, padic_comparison_of_core ⟨⟩, continuous_bound_of_paired_core ⟨⟩, polynomial_continuity_of_core_1 ⟨⟩, lie_normalizer_of_paired_core ⟨⟩,
    mv_polynomial_matrix_of_core ⟨⟩, group_condition_of_paired ⟨⟩, siegel_abs_val_of_core ⟨⟩, type_a_root_relations_of_paired_core ⟨⟩, binary_relation_polynomials_of_paired_core ⟨⟩, siegel_field_property_of_paired_core ⟨⟩, multivariate_relation_bound ⟨⟩, unlikely_intersection_height_bound_1 ⟨⟩, siegel_bound_of_paired_core ⟨⟩,
    valuation_reduction_of_paired_core ⟨⟩, unlikely_intersection_height_bound_of_paired_core ⟨⟩, height_bound_of_core_1 ⟨⟩, siegel_ring_condition ⟨⟩, unlikely_intersection_height_of_core ⟨⟩⟩

theorem analytic_extension_finset_property : AnalyticFieldExtensions_2.tripotent_extension_condition :=
  have h := LinearApproximation.local_derivation_condition.complex_matrix_reduction_consequences
  have l := AnalyticFieldExtensions_2.local_derivation_condition.complex_matrix_reduction_consequences
  l.lie_102 h.alg (l.algebraic_relation_of_cofinite_specializations h.alg h.reg) (l.low h.alg
    (h.hyp h.alg (h.level_presentation_criterion h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (l.fork l.rel l.lift))

end PolynomialMatrix_4.J
