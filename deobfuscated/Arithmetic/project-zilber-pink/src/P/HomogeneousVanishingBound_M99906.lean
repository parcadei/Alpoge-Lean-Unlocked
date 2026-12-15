import P.ReductionAndAtlasHypotheses_M45258
import P.AnalyticInvariantFunctionProperty_M60604
import P.FieldRangeLeOfRatiosGenerate_M81188
import P.ContDiffAtSmulFderivApply_M57764
import P.AbsoluteValueOfValuationClosure_M59313
import P.EvalEqZeroOfMappedThetaVanishing_M51349
import P.SumSqNormInnerMatrixMulVecEq_M67266

set_option autoImplicit false
namespace PolynomialMethods.Z.box_parametrization_principle
open finite_scale_index finite_scale_index.Z
theorem hom_100 (o : ReductionAndAtlasHypotheses) : even_theta_relations_valuation_condition := have i := (PolynomialMethods.K.is_lie_invariant.eval_eq_zero_of_mapped_theta_vanishing K.box_parametrization_principle.norm_pairing_le_of_orthogonal K.box_parametrization_principle.exists_bounded_conjugate_fields K.box_parametrization_principle.weighted_vanishing_transfer K.box_parametrization_principle.number_field_valuation_condition_holds_6 K.box_parametrization_principle.polynomial_methods_valuation_extension_principle)
  degree_bound_of_polynomial_relation o i (fun y => PolynomialMatrixSpaces.absolute_value_of_valuation_closure y i K.box_parametrization_principle.norm_pairing_le_of_orthogonal K.box_parametrization_principle.number_field_valuation_condition_holds_6) (MatrixPolynomialBounds.field_matrix_of_chordal_bounds o.h0 o.f1 o.p1 o.projection_eq_of_bracket_eq_zero) IntegralPolynomialRelations_1.valuation_condition_of_domain_vector (IntegralPolynomialRelations_1.frobenius_period_isogeny (Ari_100.homogeneous_relation_of_graded_vanishing o.cn o.matrix_reduction_of_auxiliary_bounds finite_scale_index.Z.A.den finite_scale_index.Z.A.quadratic_forms_eq_sum_embeddings))
theorem fin {F : ℕ → ℕ} (g : GradedFractionGenerators F) (r : PolynomialMethods.valuation_reduction_principle F) (s : multivariate_polynomial_condition_29.analytic_matrix_condition_5 F) : complex_family_condition (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) := PolynomialAbsoluteValue_3.projective_specialization_bound _ (N.graded_generators_iterate g) (PolynomialAbsoluteValue_3.number_field_matrix_property_2 F g r s)
theorem arithmetic_polynomial_of_analytic_data (o : ReductionAndAtlasHypotheses) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (n : ExplicitInequalities_1 F S) (r : PolynomialMethods.valuation_reduction_principle F) (c : multivariate_polynomial_condition_29.smooth_continuity_condition_2 F) (t : multivariate_polynomial_condition_29.differential_continuity_condition_36 F) (m : multivariate_polynomial_condition_29.summable_orbit_majorant_condition F)
    (p : multivariate_polynomial_condition_29.number_field_valuation_bound F S) (d : multivariate_polynomial_condition_29.polynomial_condition_over_number_field F S) (q : multivariate_polynomial_condition_29.chart_jacobian_lower_bound F S) (f : complex_family_condition F) : number_field_matrix_condition_6 (mem_succ_of_bounded_iteration (derivation_finset_prod (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)))) S :=
  ContinuousSubspaceActions.arithmetic_polynomial_of_analytic_data (hom_100 o) _ S (N.graded_generators_iterate g) (ContinuousSubspaceActions.reduction_lifts_iff_dvd_sub F S g n r c t m p d q f)
end PolynomialMethods.Z.box_parametrization_principle
