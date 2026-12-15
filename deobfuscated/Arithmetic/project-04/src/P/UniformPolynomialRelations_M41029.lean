import P.RankedValueSpace_M16746
import P.IsTranscendenceBasisSumElim_M19827
import P.ExistsLogHeightBoundAeval_M63374
import P.ExistsMapOfAevalEqZeroIff_M66159
import P.ExistsUniversalSupportPolynomial_M69354
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntermediateFieldIntegrality_3.Y
open MvPolynomial IntermediateField Set
open DynamicalSetting_1 (base_field)

theorem uniform_polynomial_relations (uniform_points_of_parabolic_condition : UniformPoints_1.Y.bounded_ratio_generators_of_general_type) (fraction_field_evaluation : UniformPoints_1.Y.analytic_derivative_condition_66) (pow : UniformBounds_1.differential_span_height_comparison) (sub : UniformBounds_1.parabolic_automorphism_condition) (down : UniformBounds_1.mv_polynomial_elimination_condition) (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition)
    (h_arg_10645 : IntegralPolynomialRelations_3.number_field_place_condition_2) (ids : IntegralPolynomialRelations_3.independent_tuple_expression_bounds) : UniformPoints_1.Y.general_type_subfield_existence_condition := by
  intro exists_monic_division_degree_bound wp
  obtain ⟨C₁, evr_100, uniform_points_of_parabolic_condition⟩ := uniform_points_of_parabolic_condition exists_monic_division_degree_bound
  obtain ⟨C₂, blm_100, fraction_field_evaluation⟩ := fraction_field_evaluation
  refine ⟨_, fun _ => le_rfl, fun s => ?_⟩
  intro K ι _ _ _ _ _ N T η n hT cont_diff_at_smul_fderiv_apply hd
  obtain ⟨_, L, _, _, ξ, a', b', W, hξ, -, -, hW, nb, gt⟩ := hd
  have le : W ≤ adjoin K (range ξ) := hW.trans_le (valuation_eval_degree_bound ξ a' b')
  clear hW
  obtain ⟨a, ha, a0, rfl⟩ := uniform_points_of_parabolic_condition s K ι N T η n hT L ξ hξ W le gt
  obtain ⟨B, g, G, hB, hg, hG, hC⟩ := exists_uniform_lattice_bound_1 ValuedPolynomialExtension_1.W.factor_pos_and_le (evr_100 s)
  obtain ⟨Ω, F, _, _, _, _, _, _, _, _, cl, al, _, e, cartan_sum_bracket_generators, rfl⟩ := exists_valuation_adapted_coordinates η
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, q, d, t, y, z, θ, ω, w, e', rfl, top, hX, exists_iterate_stable_prime_subset, fr, tt, h_arg_4398, c1, c2, tb, coordinate_bound_of_growth, h_loc_6218,
    ⟨P, P0, bounded_bilinear_relation_complexity, component_mul_projection_apply⟩, hw, eq, gt', h_ne_zero_16⟩ := pre cont_diff_and_polynomial_of_linear_generators finite_closure_of_mul_sub_mul h_arg_10645 ids down F cartan_sum_bracket_generators cont_diff_at_smul_fderiv_apply n hT hξ ha a0 gt nb hB hg hG
  obtain ⟨r, tendsto_inv_pow_at_top_zero, h1, h2, -⟩ := IntermediateFieldValuations_2.V.lead tb.1 P0 bounded_bilinear_relation_complexity component_mul_projection_apply
  obtain ⟨D, d', u, θ', P', d0, fueter_polya_count, local_condition_of_not_dvd, hx, p0, f670928, l⟩ := fraction_field_evaluation (IntegralPolynomialRelations_3.U 3 G + 2) base_field Ω R F M (Fin d) (Fin (N + 1) ⊕ ι) j q t y ω w e' cl al exists_iterate_stable_prime_subset fr
    tt h_arg_4398 ⟨c1, tb, coordinate_bound_of_growth, θ, h_loc_6218, r.1, fun z => tendsto_inv_pow_at_top_zero (Subtype.ext z), IntermediateFieldValuations_2.V.singleton_minor_iff_exists_multiplier.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩ c2 hw eq gt' h_ne_zero_16
  obtain ⟨ζ, h3, h4, h5⟩ := fin pow sub (fun E _ _ _ => ValuationBasis.Y.exists_map_of_aeval_eq_zero_iff Ω K E) cartan_sum_bracket_generators top exists_iterate_stable_prime_subset D d0 local_condition_of_not_dvd (ack_pos 8 _)
    fun L _ _ _ _ => geometric_reduction_of_transcendence wp exists_iterate_stable_prime_subset tt fueter_polya_count local_condition_of_not_dvd hx p0 f670928 l L
  exact ⟨_, hC _ (blm_100 _), ζ, fun i => (hX _).1 (h3 i), fun x h => h4 x fun i => (hX _).2 (h i), h5⟩
end UniformPoints_1.IntermediateFieldIntegrality_3.Y
