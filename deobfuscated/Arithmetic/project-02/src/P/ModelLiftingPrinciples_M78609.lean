import P.ProjectiveImageCriterion_M51939
import P.Core_M22239
import P.ExistsBihomogeneousCoordinates_M79737
import P.Core_M11301
import P.ValuationBoundOfGrowthDuality_M43305
import P.AbsoluteValueBoundOfPolynomialConditio_M48619
import P.ConePolynomialInterpolation_M12923
import P.ContDiffClmApplyOfContDiff_M25759
import P.IdealBoundOfEquivariantInterpolation_M28997
import P.NumberFieldCoordinateConditions_M94029
import P.Scheme_M29356

namespace w_arith.EffectiveForm_1
open ValuedFieldExtensions_5 IntermediateFieldIndependence_2

structure ModelLiftingPrinciples : Prop where
  polynomial_relation_condition_holds_11 : polynomial_relation_condition_83
  polynomial_degree_condition_holds_2 : polynomial_degree_condition_146
  mv_polynomial_specialization_2 : polynomial_height_condition_25
  dedekind_ideal_condition_of_smooth_frame : finite_span_bound_3
  integrality_reduction_holds : integrality_reduction
  number_field_polynomial_computation : ordered_root_data_reduction
  number_field_polynomial_abs_bound : search_encoding_bounds_of_absolute_value_bound
  chart_fiber : archimedean_place_condition_1
  mv_polynomial_field_restriction : intermediate_field_polynomial_condition_46
  mv_polynomial_field_extension : polynomial_evaluation_condition_22
  intermediate_field_polynomial_evaluation_1 : polynomial_extension_condition_17
  intermediate_field_polynomial_identity : polynomial_elimination_condition_19
  mv_polynomial_coefficient_property : polynomial_subfield_condition_2
  integral_abs_intermediate_field : absolute_value_family_condition
  intermediate_field_abs_valuation : extension_bound_condition_1
  abs_valuation_compatibility : intermediate_field_place_condition_1
  polynomial_identity_of_valuation_and_bound : auxiliary_core_condition
  intermediate_field_abs_property : absolute_value_extension_condition_26
  polynomial_abs_intermediate_field : intermediate_field_absolute_value_condition
  mv_polynomial_abs_intermediate_field : absolute_value_compatibility_5
  intermediate_abs_bound_holds : intermediate_abs_bound
  absolute_value_finite_family : intermediate_abs_comparison
  absolute_value_log_bound : intermediate_abs_condition
  intermediate_field_abs_bounds_of_integrality : integral_absolute_value_condition_3
  integral_abs_bound : absolute_integral_condition
  abs_integral_property : absolute_value_integral_bound
  number_field_extension_condition_holds_13 : number_field_extension_condition_47
  valuation_norm_bound_holds : valuation_norm_bound
  mvpoly_absolute_value_bound : mv_polynomial_restriction
  polynomial_core_property : index_block_hypothesis
  polynomial_generator_condition_holds : polynomial_generator_condition_3
  polynomial_relation_over_subfield : parameter_interpolation_condition
  intermediate_field_mv_polynomial : polynomial_extension_condition_6
  polynomial_substitution_over_subfield : intermediate_field_degree_condition_28
  subfield_polynomial_criterion : polynomial_relation_condition_14
  polynomial_abs_bound_of_bivariate_encoding : polynomial_abs_bound_of_valuation_chain
  intermediate_polynomial_condition_holds_6 : intermediate_polynomial_condition_56
  subfield_polynomial_identity : polynomial_adjoin_condition
  nat_indexed_polynomial_property : intermediate_field_polynomial_condition_43
  parameter_polynomial_condition_holds : parameter_polynomial_condition
  mv_polynomial_relation_over_subfield : polynomial_representation_condition_7
  intermediate_polynomial_criterion_holds : intermediate_polynomial_criterion_2
  valuation_ring_criterion : ring_structure_condition
  intermediate_field_coefficient_condition : intermediate_field_polynomial_condition_67
  finite_subfield_polynomial_relation : polynomial_extension_condition_3
  to_affine_spec : lift_of_valuation_and_nonresonance
  intermediate_polynomial_matrix_bound : intermediate_field_bounds_of_pullback_and_span
  intermediate_polynomial_bound_holds_1 : intermediate_polynomial_bound_4
  polynomial_matrix_relation : intermediate_polynomial_condition_26
  abs_polynomial_over_subfield : intermediate_field_polynomial_condition_6
  intermediate_field_polynomial_family : polynomial_descent_condition_16
  finite_intermediate_field_relations : polynomial_extension_condition_50
  finite_number_field_abs_bound : ideal_norm_of_absolute_value_extension
  intermediate_field_dedekind_property : ideal_generator_condition_1
  number_field_mv_polynomial_relation : exists_smooth_cover
  dedekind_extension_of_integrality : number_field_ideal_condition_46
  number_field_abs_ideal_bound : dedekind_domain_condition_7
  number_field_computation : dedekind_extension_condition_25
  ideal_lattice_condition_holds : ideal_lattice_condition
  number_field_ideal_relation_1 : ideal_height_condition_7
  dedekind_ideal_condition_holds_2 : principal_ideal_of_factorization_and_derivation
  number_field_measure_property_2 : local_derivative_bound_1
  ideal_norm_condition_holds_3 : ideal_norm_condition_13
  dedekind_polynomial_relation : finite_place_condition_38
  number_field_polynomial_ideal_condition : dedekind_arithmetic_condition_27
  number_field_integer_ring_property : dedekind_number_field_condition_8
  finite_ideal_family_condition : dedekind_height_condition_24
  subfield_ideal_relation : dedekind_fiber_condition
  dedekind_abs_condition : ideal_support_condition_2
  number_field_integrality_condition_holds_1 : number_field_integrality_condition_30
  dedekind_ideal_property_1 : prime_norm_condition_5
  number_field_ideal_valuation : dedekind_extension_condition_65
  dedekind_integrality_condition_holds : dedekind_integrality_condition_2
  dedekind_ideal_relation : dedekind_ideal_condition_24
  subfield_ideal_norm_bound : dedekind_number_field_condition_51
  intermediate_field_norm_condition_1 : ideal_residue_condition_1
  arithmetic_ideal_condition_holds_2 : arithmetic_ideal_condition_3

theorem ModelLiftingPrinciples.field_ring_property_of_local_comparison (h : ModelLiftingPrinciples) (t : GrowthDualityHypotheses) (o : ReductionAndAtlasHypotheses) (u : ValuativeSubspaces.Dual) : AnalyticAlgebraicHypotheses :=
  have c := o.exists_map_of_projective_relations.has_100
  have a := o.exists_map_of_projective_relations.valuation_group_data
  have p := o.place
  have ty := h.polynomial_degree_condition_holds_2 t
  have co := h.polynomial_relation_condition_holds_11 t ty
  have ou := h.mv_polynomial_specialization_2 t ty co
  have cm := h.integrality_reduction_holds t co ou (h.dedekind_ideal_condition_of_smooth_frame t ty ou)
  have matrix_transform_bound_mono_1 := h.number_field_polynomial_computation t co cm
  have is_term_sum := h.number_field_polynomial_abs_bound t
  have li := h.chart_fiber t ty is_term_sum co cm matrix_transform_bound_mono_1
  have al := h.mv_polynomial_field_restriction t is_term_sum cm
  have transfer_definable_iff_from_distinguished_model := h.mv_polynomial_field_extension ty is_term_sum al
  have tr := h.intermediate_field_polynomial_evaluation_1 t transfer_definable_iff_from_distinguished_model
  have pd := h.polynomial_generator_condition_holds c
  have definable_of_prime_presentations := h.polynomial_relation_over_subfield c pd
  have exists_factorial_unit_bound := h.intermediate_field_mv_polynomial c pd
  have chart_linear_comp_eq_transition := h.polynomial_substitution_over_subfield c transfer_definable_iff_from_distinguished_model tr
  have re := h.subfield_polynomial_criterion c pd exists_factorial_unit_bound chart_linear_comp_eq_transition
  have partial_derivative_relations := h.polynomial_abs_bound_of_bivariate_encoding c pd chart_linear_comp_eq_transition
  have kl := h.subfield_polynomial_identity c transfer_definable_iff_from_distinguished_model tr pd definable_of_prime_presentations exists_factorial_unit_bound partial_derivative_relations (h.intermediate_polynomial_condition_holds_6 transfer_definable_iff_from_distinguished_model tr pd exists_factorial_unit_bound chart_linear_comp_eq_transition re)
  have integral_projection_criterion := h.intermediate_abs_bound_holds transfer_definable_iff_from_distinguished_model tr
  have local_congruence_of_intertwining := h.absolute_value_finite_family integral_projection_criterion
  have ce := h.integral_abs_intermediate_field t is_term_sum
  have cartan_sum_bracket_generators := h.intermediate_field_abs_property t cm
  have exists_injective_matrix_extension := Data_1.height_sum_condition_holds o.val.valuation_compatibility_16 p
  have pb := h.intermediate_field_abs_bounds_of_integrality (RingExpr.polynomial_equation_condition_holds a u RingExpr.valuation_equivalence_condition_holds o.term.valuation_matrix_of_block_normal_form)
    (RingExpr.integral_extension_law (RingExpr.absolute_valuation_compatibility_1 o.exists_map_of_projective_relations.transcendental_place_valuation o.val.scaled_ball_mean_le_integral o.val.poly) RingExpr.absolute_valuation_ideal_bound) ce
  have de := h.mv_polynomial_abs_intermediate_field t ty is_term_sum cm matrix_transform_bound_mono_1 ce (h.abs_valuation_compatibility c a ce) h.polynomial_identity_of_valuation_and_bound cartan_sum_bracket_generators
    (h.polynomial_abs_intermediate_field t ty li ce pb (h.intermediate_field_abs_valuation c a ce) cartan_sum_bracket_generators)
  have padic_series_coeff := h.valuation_norm_bound_holds p (Data_1.valuation_extension_law_1 p exists_injective_matrix_extension) transfer_definable_iff_from_distinguished_model tr (h.mv_polynomial_coefficient_property t is_term_sum li al transfer_definable_iff_from_distinguished_model tr) (h.number_field_extension_condition_holds_13 p exists_injective_matrix_extension)
  ⟨transfer_definable_iff_from_distinguished_model, tr, h.intermediate_field_polynomial_identity t is_term_sum li al transfer_definable_iff_from_distinguished_model, pd, definable_of_prime_presentations, exists_factorial_unit_bound, chart_linear_comp_eq_transition, kl, h.parameter_polynomial_condition_holds c transfer_definable_iff_from_distinguished_model tr pd definable_of_prime_presentations exists_factorial_unit_bound kl (h.nat_indexed_polynomial_property c transfer_definable_iff_from_distinguished_model tr pd definable_of_prime_presentations re partial_derivative_relations kl),
    h.mv_polynomial_relation_over_subfield transfer_definable_iff_from_distinguished_model tr chart_linear_comp_eq_transition, integral_projection_criterion, local_congruence_of_intertwining, h.absolute_value_log_bound integral_projection_criterion local_congruence_of_intertwining, padic_series_coeff, h.mvpoly_absolute_value_bound p (RingExpr.valuation_continuity_condition_holds p) integral_projection_criterion padic_series_coeff,
    h.polynomial_core_property a p exists_injective_matrix_extension transfer_definable_iff_from_distinguished_model tr integral_projection_criterion (h.abs_integral_property p al transfer_definable_iff_from_distinguished_model tr de ce (h.integral_abs_bound p exists_injective_matrix_extension ce)) padic_series_coeff⟩

open Data_1 in
theorem ModelLiftingPrinciples.valuation_estimate_of_local_coordinates (h : ModelLiftingPrinciples) (o : ReductionAndAtlasHypotheses) (n : AnalyticAlgebraicHypotheses) (l : Loc.GrowthDualityHypotheses) (f : lower_bound_of_linear_form_bounds) :
    dedekind_lattice_condition_4 ∧ wit_100.weighted_sum_le_height_error :=
  have c := o.exists_map_of_projective_relations.has_100
  have wo := h.intermediate_polynomial_criterion_holds o n
  have real_imag_entry_realizations := h.valuation_ring_criterion o n
  have en := h.finite_subfield_polynomial_relation o n
  have li := h.to_affine_spec o
  have mm := h.intermediate_polynomial_matrix_bound n.alg n.mon
  have st := h.abs_polynomial_over_subfield o n wo real_imag_entry_realizations (h.intermediate_field_coefficient_condition o n wo li) en li mm.1 mm.2
  ⟨h.intermediate_field_norm_condition_1 (h.subfield_ideal_norm_bound l) (generator_index o.term o.eventually_transfer_to_alg_closed_fields (real_absolute_value_estimate c o.val.relation_of_nonmembership)
      (nonnegative_absolute_value_estimate o.term (global_height_condition_holds o.term)) (global_height_condition_of_filtration c o.val.relation_of_nonmembership o.term.exists_complementary_rank_minor)) st
      (h.intermediate_field_polynomial_family o n (Loc.valuation_bound_of_growth_duality l) f wo real_imag_entry_realizations en li (h.intermediate_polynomial_bound_holds_1 n.alg n.mon n.trop mm.1 mm.2)),
    h.finite_intermediate_field_relations o n (Loc.valuation_bound_of_growth_duality l).2.1 (wit_100.number_field_bound_of_normal_level o.exists_map_of_projective_relations o.homogeneous_ideal_dependence) (wit_100.linear_independence_of_constants_field c) (wit_100.index l) wo real_imag_entry_realizations en li
      (h.polynomial_matrix_relation n.alg n.mon n.trop mm.1 mm.2) st⟩

open valued_extension_condition in
theorem ModelLiftingPrinciples.polynomial_and_ideal_conditions (h : ModelLiftingPrinciples) (g : ConePolynomialSystem.ValuationGrowthHypotheses) (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (s : EquivariantVectorCovectorFamily.intermediate_field_valuation_extension_condition_3) (f : finite_support_and_local_vanishing)
    (pl : quadratic_presentation_height_bound) (d : uniform_padic_ratio_approximation) (a : dedekind_lattice_condition_4) (mv : wit_100.weighted_sum_le_height_error) :
    residue_model_polynomial_vector_condition ∧ computable_curve_residue_degree_bounds ∧ computable_log_norm_sum_bound :=
  have p := g.place
  have v := g.val
  have k := g.extend_absolute_value
  have m := spectral_hypotheses_of_extension_laws p
  have sl := h.intermediate_field_dedekind_property p
  have bounded_aeval_int := h.dedekind_extension_of_integrality p sl
  have pi := h.number_field_measure_property_2 v k.form k.eq
  have lo := h.dedekind_abs_condition g (h.subfield_ideal_relation g)
  have group_action_of_lie_data := (ConePolynomialSystem.done g).1
  have ce := h.dedekind_polynomial_relation p v k.form
    (absolute_value_normalization v m.pole (polynomial_absolute_value_normalization p v (radial_contraction_finite_bound v)) (absolute_height_coefficient_bound_holds v k.form) (absolute_height_field_bound_holds p g.rat))
    (finite_place_frame_estimate p k.form (absolute_height_power_bound_holds v) (local_absolute_value_comparison v (radial_contraction_finite_bound v)) (absolute_value_condition_of_radial_contraction_1 v) (square_corner_bounds_of_radial_contraction v))
    (matrix_bound_of_differential_exactness v g.rat k.form (global_absolute_value_comparison v)) (h.finite_number_field_abs_bound p)
  have exists_diagonalizing_matrix := h.finite_ideal_family_condition p k.form (h.dedekind_ideal_condition_holds_2 (h.number_field_ideal_relation_1 p sl (h.ideal_lattice_condition_holds d)) h.number_field_mv_polynomial_relation m.coords)
    (h.number_field_integer_ring_property p m k.form (absolute_value_condition_of_extension_laws p) (log_bound_of_extension_laws p (number_field_place_sum_bound p)) (h.number_field_abs_ideal_bound p m bounded_aeval_int)
      (h.ideal_norm_condition_holds_3 p k g.matrix_absolute_value_condition pi) (h.number_field_polynomial_ideal_condition p m bounded_aeval_int ce)) a
  h.arithmetic_ideal_condition_holds_2 f (UniformTestBounds.done g.scheme_absolute_value_data g.has_100 s)
    (h.dedekind_ideal_property_1 g (Scheme.cone_polynomial_interpolation g.scheme_absolute_value_data g.has_100) group_action_of_lie_data (h.number_field_integrality_condition_holds_1 g lo) pl exists_diagonalizing_matrix)
    (h.dedekind_ideal_relation g group_action_of_lie_data (wit_100.ideal_bound_of_equivariant_interpolation g.scheme_absolute_value_data g.has_100 s) pl mv (h.number_field_ideal_valuation g) (h.dedekind_integrality_condition_holds g sp pi lo))

end w_arith.EffectiveForm_1
