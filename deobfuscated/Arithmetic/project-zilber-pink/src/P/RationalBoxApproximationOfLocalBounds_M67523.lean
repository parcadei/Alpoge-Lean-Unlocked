import P.ExistsContinuousPolynomialDividedDiffe_M42837
import P.RationalBoxHeightEstimate_M94929
import P.EventuallyAnalyticOrbitRelation_M74573
import P.IsTranscendenceBasisSumElim_M88954
import P.FactorialMemPrimeOfLogNormBound_M08909

set_option autoImplicit false
namespace PolynomialMethods.Q
open finite_scale_index PolynomialMethods.J PolynomialMethods.K

theorem rational_box_approximation_of_local_bounds (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (sp : fib_100.tagged_matrix_inverse_separation_condition) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (ch : RationalBoxApproximation.differential_continuity_condition_36) (nu : RationalBoxApproximation.finite_fiber_closure) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15)
    (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (exists_bezout_on_zero_locus : B.finite_encoding_bound) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.F.field_matrix_condition) (fa : PolynomialMethods.F.projective_image_growth_condition_1) (F : ℕ → ℕ) (g : FixedFieldGeneratorBounds F)
    (re : valuation_reduction_principle (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)))) (ok : EffectiveMatrixTransfer (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F))))) : denominator_number_field_valuation_condition :=
  have g1 := graded_generators_iterate g.toGradedFractionGenerators
  have g2 := graded_generators_iterate g1
  have lift_compatibility_of_intertwining : FixedFieldGeneratorBounds (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F))) := ⟨graded_generators_iterate g2, fun R => (g.pair_eq_code_of_equality R).trans ((le_iteration_bound g.toGradedFractionGenerators R).trans ((le_iteration_bound g1 R).trans (le_iteration_bound g2 R)))⟩
  PolynomialMethods.F.adjoint_translation_formula.polynomial_filtration cont_diff_at_smul_fderiv_apply fa (power_series_map_of_derivations lv exists_valuation_comparison_family exists_bezout_on_zero_locus n1) _ ok (PolynomialMethods.F.arithmetic_conditions_of_height_bounds lv fr ho ch nu zero_free_polydisc_iff_ring_bifiltration box_parametrization_principle.arithmetic_valuation_condition_holds box_parametrization_principle.exists_bounded_conjugate_fields (box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ) box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing _ lift_compatibility_of_intertwining)
    (exists_polynomial_relations_of_integral lv exists_valuation_comparison_family exists_bezout_on_zero_locus symplectic_comparison_of_auxiliary_bounds zero_free_polydisc_iff_ring_bifiltration _ lift_compatibility_of_intertwining re (affine_lie_morphism_of_torsion_fixed count_le_succ_height_mul_pi sp _ g2 (prime_finset_condition_6.ProjectivePolynomial.is_semisimple_ad_of_commuting ⟨g1, fun _ => le_rfl⟩)
      (prime_finset_condition_6.IntegralLinearAlgebra.valuation_matrix_product_bound_1 (prime_finset_condition_6.polynomial_expression_bound_map_of_monomials g1.le) ⟨g1, fun _ => le_rfl⟩ (prime_finset_condition_6.ProjectivePolynomial.is_semisimple_ad_of_commuting ⟨g.toGradedFractionGenerators, fun _ => le_rfl⟩))))

end PolynomialMethods.Q
