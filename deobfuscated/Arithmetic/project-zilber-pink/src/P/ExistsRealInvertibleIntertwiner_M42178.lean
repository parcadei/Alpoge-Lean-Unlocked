import P.ThetaLevelHypotheses_M10256
import P.AnalyticBoundOfSymplecticAction_M89163
import P.ExistsRealInvertibleIntertwiner_M68445
import P.PrimeQuotientSubstitutionRelations_M63312
import P.PairedCoreHypotheses_M18220

set_option autoImplicit false
namespace differential_continuity_condition.FermionicVacuumRelations
open SiegelGeometry PairedCoreConstructions

theorem projection_sum_smul_eq_self : Top.ThetaLevelHypotheses := by
  refine ⟨coefficient_norm_of_paired_core ⟨⟩, nondegenerate_matrix_conditions_of_core ⟨⟩, exponential_coordinates_of_paired_core ⟨⟩, mv_polynomial_matrix_of_core ⟨⟩, group_condition_of_paired ⟨⟩, binary_map_property_of_paired_core ⟨⟩, polynomial_elimination_of_core_1 ⟨⟩, siegel_polynomial_condition_of_core ⟨⟩, siegel_polynomial_atlas ⟨⟩,
    exists_symplectic_shift_of_paired_core ⟨⟩, complex_matrix_of_core ⟨⟩, siegel_zilber_pink_height_bound ⟨⟩, fun g => ?_⟩
  obtain ⟨c, hc, h_loc_10644⟩ := valuation_reduction_of_paired_core ⟨⟩ g
  obtain ⟨M₀, h₀, h⟩ := ((((siegel_differentiability_of_paired_core ⟨⟩ g).eve_100 (unlikely_intersection_height_bound_of_paired_core ⟨⟩ g)).eve_100 (admissible_forms_of_paired_core_2 ⟨⟩ g)).eve_100 (siegel_polynomial_relation_of_paired_core ⟨⟩ g c hc)).eve_100
    (theta_field_of_paired_core_1 ⟨⟩ g)
  refine ⟨M₀, h₀, fun M m1 dot_product_singleton_words => ?_⟩
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, c', k, hk⟩ := h M m1 dot_product_singleton_words
  have hs := padic_isometric_action_of_paired_core ⟨⟩ g _ 𝒯 l ga
  have hm := uniform_valuative_of_paired_core ⟨⟩ g _ 𝒯 l
  refine ⟨𝒯, l, (siegel_finiteness_of_paired_core ⟨⟩ _ _ _ _ _ hm).1, (chordal_distance_properties_of_core ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs).1,
    finite_type_of_paired_core ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs ⟨c', k, fun d p hp hd => ?_⟩ (multivariate_condition_of_paired_core ⟨⟩ g _ 𝒯 c l as hc h_loc_10644 co)⟩
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
  exact ⟨n, h4, (((siegel_polynomial_atlas ⟨⟩ g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

theorem exists_real_invertible_intertwiner : quantitative_matrix_descent_criterion := quantitative_matrix_descent_criterion.exists_real_invertible_intertwiner (valuation_reduction_of_paired_core ⟨⟩) (polynomial_hypothesis_of_paired_core ⟨⟩) (nondegenerate_matrix_conditions_of_core ⟨⟩) (period_coordinates_of_paired ⟨⟩) (lie_trace_nondegeneracy_of_paired_core ⟨⟩) (mv_polynomial_matrix_of_core ⟨⟩) (group_condition_of_paired ⟨⟩)

theorem shafarevich_finiteness_of_radical_derivation (sum_mul_vec_smul : is_regular_within_at) (filtered_independent_frame : matrix_norm_bound_1) (matrix_norm_bound_of_independence : rational_box_matrix_norm_bound) (isi_100 : matrix_descent_1) : Quantitative_1 :=
  Top.polynomial_reduction_of_local_bounds projection_sum_smul_eq_self exists_real_invertible_intertwiner matrix_norm_bound_of_independence isi_100 (intermediate_field_matrix_condition_8.integral_mvpoly_mem_range projection_sum_smul_eq_self.l1 projection_sum_smul_eq_self.polynomial_matrix_data_5 (prime_level_of_paired_core ⟨⟩) sum_mul_vec_smul filtered_independent_frame matrix_norm_bound_of_independence isi_100) (local_conjugate_weight_compatibility.prime_quotient_substitution_relations projection_sum_smul_eq_self.l1) (analytic_map_differential_bound.analytic_bound_of_symplectic_action projection_sum_smul_eq_self.n1)

end differential_continuity_condition.FermionicVacuumRelations
