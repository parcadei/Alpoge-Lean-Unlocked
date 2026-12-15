import P.SiegelReductionOfRootRelations_M84998
import P.IsTermGroupedCoefficients_M97021
import P.PairedCoreHypotheses_M72674

open CoreConstructions in
theorem CoreConstructions.siegel_reduction_of_root_relations (o : PairedCoreHypotheses) : finite_scale_index.torsion_map_lifting :=
  finite_scale_index.cross_ratios_in_subfield.siegel_reduction_of_root_relations (valuation_reduction_of_paired_core o) (nondegenerate_matrix_conditions_of_core o) (type_a_root_relations_of_paired_core o) (siegel_field_property_of_paired_core o) BasicConstructions.quadratic_growth_remainder_bounds (scale_condition_of_paired_core o) (finite_scale_of_paired_core o) (analytic_condition_of_paired_core o) (fiber_analytic_bound_of_core_1 o)
    (joint_filtration_of_paired o) (valuative_matrix_of_paired_core o) fun S => intermediate_field_of_paired_core_2 o S (theta_admissible_of_paired_core o S) (weighted_degree_of_even_theta o S) (polynomial_core_of_paired_core o S)
theorem CoreConstructions.hom_200 : ArithmeticDifferential.FiniteScaleHypotheses → finite_scale_index.torsion_map_lifting := fun h => CoreConstructions.siegel_reduction_of_root_relations ⟨h.valuation_subring_coordinate_criterion, h.ch⟩
