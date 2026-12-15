import P.RelativeBoundsAndRelativeAbc_M05736
import P.RationalBoxApproximationOfLocalBounds_M67523
import P.ExistsBezoutOnZeroLocus_M29713
import P.AevalPreservesCongruence_M13995
import P.BoundedPolynomialProjection_M93931
import P.PowerSeriesMapOfDerivations_M58114
import P.VanishingOfBaseFieldVanishing_M60530
import P.RelIndexBoundAndFiniteCover_M60658

set_option autoImplicit false
namespace PolynomialMethods.ArithmeticPolynomials_9
open CoreConstructions PolynomialMethods.F.box_parametrization_principle PolynomialMethods.J IntegralExtensionTheory
variable (o : PairedCoreHypotheses)
include o
theorem exists_bezout_on_zero_locus : B.finite_encoding_bound := B.ValuedSubfields_1.exists_bezout_on_zero_locus (exists_symplectic_shift_of_paired_core o) (complex_matrix_of_core o) (siegel_zilber_pink_height_bound o) (siegel_finiteness_of_paired_core o) (binary_polynomial_of_paired_core o) (canonical_heights_of_paired_core_1 o) (lie_trace_nondegenerate_of_core o)
  (module_condition_of_paired_core_1 o) (finite_field_condition_of_core_2 o) (valuation_condition_of_paired_core_1 o) (paired_core_implies_box_condition o) (approximation_of_paired_core o) (box_approximation_of_paired o) (dehomogenization_coeff_of_paired_core o) (valuative_field_theorem o) (abs_value_condition_of_paired_core o)
theorem galois_valuation_estimate : B.cut_out_in_weight_translate_and_iterate := B.rational_matrix_point_condition.polynomial_condition_of_prime_field (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o)
theorem exists_polynomial_relations_of_integral (F : ℕ → ℕ) (g : FixedFieldGeneratorBounds F) (re : valuation_reduction_principle (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)))) : Q.valuation_restriction_neighborhood_condition (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)))) :=
  have g1 := graded_generators_iterate g.toGradedFractionGenerators
  have g2 := graded_generators_iterate g1
  Q.exists_polynomial_relations_of_integral (canonical_heights_of_paired_core_1 o) (dehomogenization_coeff_of_paired_core o) (exists_bezout_on_zero_locus o) (valuation_condition_of_paired_core_1 o) (box_approximation_of_paired o) _
    ⟨graded_generators_iterate g2, fun R => (g.pair_eq_code_of_equality R).trans ((le_iteration_bound g.toGradedFractionGenerators R).trans ((le_iteration_bound g1 R).trans (le_iteration_bound g2 R)))⟩ re
    (Q.affine_lie_morphism_of_torsion_fixed (lie_trace_nondegenerate_of_core o) (fiber_condition_of_paired_core o) _ g2 (prime_finset_condition_6.ProjectivePolynomial.is_semisimple_ad_of_commuting ⟨g1, fun _ => le_rfl⟩)
      (prime_finset_condition_6.IntegralLinearAlgebra.valuation_matrix_product_bound_1 (prime_finset_condition_6.polynomial_expression_bound_map_of_monomials g1.le) ⟨g1, fun _ => le_rfl⟩ (prime_finset_condition_6.ProjectivePolynomial.is_semisimple_ad_of_commuting ⟨g.toGradedFractionGenerators, fun _ => le_rfl⟩)))
theorem core_of_iterated_successor (field_tower_polynomial_criterion : smoothness_condition) (F : ℕ → ℕ) (g : FixedFieldGeneratorBounds F) (re : valuation_reduction_principle (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)))) (real_part_valuation : valuation_reduction_principle (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)))))
    (ok : EffectiveMatrixTransfer (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F))))) : FiltrationBreakpoints := AnalyticPolynomial_2.top (map_aeval_eq_zero_of_ker_le o)
  (PolynomialMethods.F.integral_extension_of_valuation_gap (projection_sum_smul_eq_self o) (canonical_heights_of_paired_core_1 o) (module_condition_of_paired_core_1 o) (valuation_condition_of_paired_core_1 o) (paired_core_implies_box_condition o) (approximation_of_paired_core o) (box_approximation_of_paired o) (dehomogenization_coeff_of_paired_core o)
    (finite_scale_index.finite_family_element.M.matrix_extension_of_metric_bound (lie_trace_nondegenerate_of_core o) (polynomial_continuity_of_paired_core_1 o) (polynomial_matrix_property_of_paired_core o) (finite_field_condition_of_core_2 o) (adjoint_relation_of_comparison o) (homogeneous_quotient_span_eq_iff o)))
  (PolynomialEvaluation_10.exi_104 (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (approximation_of_paired_core o) (box_approximation_of_paired_core o) (finite_fiber_closure_of_paired o) (box_approximation_of_paired o))
  (DualDerivationBasis.analytic_bound_of_arithmetic_data (finite_extension_differential_of_paired_core o) (PolynomialEvaluation_6.analytic_condition_of_canonical_heights (finite_extension_condition_of_paired_core o) (algebraic_dependence_of_paired_core o) (canonical_heights_of_paired_core_1 o)) PolynomialEvaluation_6.analytic_intermediate_field_condition_holds SmoothMap.analytic_matrix_criterion_1 SmoothMap.germ_rigidity_of_local_constancy PolynomialMatrix.exists_siegel_transform PolynomialMatrix.torsion_vanishing_of_degree_bound) PolynomialIndex.eventually_analytic_orbit_relation
  (polynomial_map_differential_condition.scale_dominates_trace_sum_mul (valuation_extension_condition_of_paired_core_1 o) (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (approximation_of_paired_core o) (box_approximation_of_paired o) IntermediateFieldPolynomial_4.intermediate_valuation_condition_holds_2 (special_linear_polynomial_differential_condition.polynomial_differential_property IntermediateFieldPolynomial_4.intermediate_valuation_condition_holds_2)) field_tower_polynomial_criterion
  (PolynomialIndex.finite_condition_of_arithmetic_valuation K.box_parametrization_principle.number_field_valuation_condition_holds_6 K.box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing K.box_parametrization_principle.exists_bounded_conjugate_fields K.box_parametrization_principle.arithmetic_valuation_condition_holds) (PolynomialIndex.power_series_map_of_derivations (canonical_heights_of_paired_core_1 o) (dehomogenization_coeff_of_paired_core o) (exists_bezout_on_zero_locus o) (galois_valuation_estimate o) (exists_symplectic_shift_of_paired_core o)) _ ok real_part_valuation (exists_polynomial_relations_of_integral o F g re)
end PolynomialMethods.ArithmeticPolynomials_9
