import P.ExistsUniversalSupportPolynomial_M93589
import P.ExistsAnalyticInverseAdd_M47488

set_option autoImplicit false
namespace PolynomialMethods.growth_subalgebra
open finite_scale_index finite_scale_index.growth_subalgebra
structure ExplicitInequalities_1 (F : ℕ → ℕ) : Prop where
  exists_universal_support_polynomial : Non_101 F parabolic_automorphism_condition_1 rfl
  rel : Non_101 F siegel_family_number_field_valuation_condition rfl
  sc : Non_101 F scalar_extension_condition_1 rfl
  exi_138 : Non_101 F eventual_linear_change_height_criterion rfl
  aut : Non_101 F zilber_pink_height_bound_13 rfl
  exists_three_factor_decomposition : Non_101 F valuative_polynomial_hypothesis rfl
  exists_adjoint_orbit_coordinates : Non_101 F valuation_ring_membership_and_factorization rfl
  lb : Non_101 F valued_field_specialization_condition rfl
  operator_relations_of_anticommutation : Non_101 F galois_level_intertwining_congruence rfl
  countable_ad_cube_eq_neg_ad : Non_101 F binary_lie_comparison_property.valuation_ideal_condition_2 rfl
  lie_102 : Non_101 F intermediate_field_valuation_extension_property rfl
  nondegenerate_level_four_frame : Non_101 F bounded_root_factorization_over_valuation_ring rfl
  canonical_height_criterion : Non_101 F weighted_irreducibility_automorphism_condition rfl
  fact : Non_101 F IntegralValuations_3.analytic_estimate_condition rfl
  exists_transform_norm_le : Non_101 F IntegralValuations_3.weighted_integrality_over_valuation_subring rfl
  reg : Non_101 F independent_multiples_small_span_bound rfl
  is_semisimple_ad_of_commuting : Non_101 F rel_101 rfl
  inv : Non_101 F integral_form_condition rfl
  inertia_action_of_finite_order : Non_101 F valuative_polynomial_condition rfl
  lang : Non_101 F polynomial_valuation_condition_9 rfl
  nil : Non_101 F valuation_growth_condition_2 rfl
theorem uniform_bound_of_galois_measure {F : ℕ → ℕ} (g : GradedFractionGenerators F) : ExplicitInequalities_1 F :=
  ⟨exists_universal_support_polynomial.to g, rel.to g, scaled_from_cols_weight_le.to g, exi_138.to g, algebraic_adjoin_of_dimension_gap.to g, exists_three_factor_decomposition.to g, exists_adjoint_orbit_coordinates.to g, signed_level_set_estimate.to g, operator_relations_of_anticommutation.to g, countable_ad_cube_eq_neg_ad.to g, lie_102.to g, nondegenerate_level_four_frame.to g, canonical_height_criterion.to g, norm_group_error_le.to g,
    exists_transform_norm_le.to g, derivation_frame_base_change.to g, is_semisimple_ad_of_commuting.to g, exi_104.to g, inertia_action_of_finite_order.to g, height_pair_log_bound.to g, aeval_zero_of_universal_vanishing.to g⟩

end PolynomialMethods.growth_subalgebra
