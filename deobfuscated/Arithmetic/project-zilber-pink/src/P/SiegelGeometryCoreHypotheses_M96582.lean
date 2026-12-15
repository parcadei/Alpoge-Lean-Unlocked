import P.ThetaLevelHypotheses_M28264
import P.ArithmeticHeightConditionOfCompatibili_M47570
import P.ArithmeticAnalyticComparison_M40301
import P.LocalOrbitComparison_M73391
import P.IsAlgebraicOfMulLeSpanPow_M34643
import P.AlgebraicPolynomialOfEmbeddingBounds_M20939
import P.PolynomialEstimateOfArithmeticCompatib_M39237
import P.AlgebraicPolynomialOfLieHeight_M24782
import P.AlgebraicConditionOfTheta_M06593
import P.ArithmeticOfFiltrationIntegrability_M69408
import P.PolynomialBoundOfHeightData_M79597
import P.AnalyticEstimateOfLocalIdentity_M20158
import P.AnalyticActionOfWeightHypotheses_M94727
import P.PolynomialOfFiniteMatrixBound_M69310
import P.PolynomialEstimateOfEmbeddingWeights_M63916

set_option autoImplicit false
namespace AlgebraicPolynomials
open finite_scale_index ArithmeticMatrix
structure SiegelGeometryCoreHypotheses : Prop where
  (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (st : SiegelGeometry.polynomial_degree_condition_73) (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1) (com_124 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2) (exists_homogeneous_of_bounded_polynomial : Sym_100.dehomogenization_coeff_spec_1) (en : is_admissible_matrix.holds_for_admissible_forms.number_field_polynomial_height_condition_6) (analytic_bound_of_sum : A.SiegelAnalyticHypotheses) (analytic_action_of_algebraic_data : exponential_coordinate_list.AnalyticActionHypotheses)
  (finite_index_of_siegel_hypotheses : block_diagonal_representation_extension) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (exi_119 : relation_witness_polynomial_condition) (exists_affine_fourth_power_repr : dyadic_bound_prod_subadditivity) (analytic_polynomial_of_lie_height_1 : analytic_polynomial_condition_11) (level_product_equiv : uniform_finite_valuation_pair_cover) (fin : polynomial_analytic_regularity) (uniform_bounds_of_certificates : closure_of_points_with_constrained_ratios)
  (level_compatibility_of_galois_comparison : analytic_polynomial_hypothesis_9) (min : uniform_second_coordinate_uniqueness) (exists_generators_with_coordinate_ratios : segment_estimate_of_transverse_separation) (two : filtration_integrability_condition_1) (lie_102 : analytic_coordinate_hypothesis) (embedding_comparison_of_general_type : valued_extension_condition_7) (matrix_condition_of_fiber_hypotheses : finite_cover_by_compatible_pairs) (matrix_condition_of_embedding_and_fiber : valuation_extension_finite_matrix_condition) (dom : local_conjugate_weight_compatibility) (aut : zilber_pink_height_bound_13)
  (closed_or_finite_span_obstruction : analytic_matrix_condition_4) (den : intermediate_field_polynomial_condition_5) (valuation_condition_of_heights : intermediate_field_valuation_condition_20) (imaginary_coordinates_transform : polynomial_relation_condition_15) (exists_period_growth_index : level_orbit_membership_transfer)
variable {k : ℕ} (b : SiegelGeometryCoreHypotheses)
include b
theorem projection_sum_smul_eq_self (lb : ArithmeticCompatibility k) (analytic_estimate_of_homogeneous_cone : is_admissible_matrix.holds_for_admissible_forms.analytic_place_condition k) : ThetaLevelHypotheses k :=
  have local_congruence_of_intertwining := arithmetic_degree_of_hypotheses b.a
  have period_lattice_transform := arithmetic_height_condition_of_compatibility lb b.a b.x
  have cl := arithmetic_analytic_comparison lb b.a b.x b.y.wp b.y.wz b.st b.deriv_eq_sub_base_value b.com_124 b.exists_homogeneous_of_bounded_polynomial
  have transport_cartan_weight := polynomial_bound_of_embedding_weights lb b.a
  have al := is_algebraic_of_mul_le_span_pow lb b.a b.x local_congruence_of_intertwining b.height_bound_of_valuation_bounds b.l1 b.exists_square_decomposition_of_quartic period_lattice_transform b.analytic_polynomial_of_lie_height_1 (arithmetic_weight_reduction lb b.a b.x b.polynomial_bound_of_canonical_heights b.l1 b.exists_square_decomposition_of_quartic period_lattice_transform cl transport_cartan_weight)
  have as := algebraic_polynomial_of_embedding_bounds b.a b.x b.analytic_bound_of_sum analytic_estimate_of_homogeneous_cone b.en b.l1 b.exi_119 b.exists_affine_fourth_power_repr b.finite_index_of_siegel_hypotheses
  have ju := polynomial_estimate_of_arithmetic_compatibility lb b.a b.x b.height_bound_of_valuation_bounds b.l1 b.exists_square_decomposition_of_quartic b.exi_119 local_congruence_of_intertwining as al
  have mk := algebraic_condition_of_theta lb b.a b.y
  have nb := polynomial_of_finite_matrix_bound b.a b.x lb b.y b.exists_square_decomposition_of_quartic b.matrix_condition_of_fiber_hypotheses b.matrix_condition_of_embedding_and_fiber b.embedding_comparison_of_general_type b.height_bound_of_valuation_bounds b.level_product_equiv b.l1 b.exi_119 local_congruence_of_intertwining period_lattice_transform al b.two ju b.lie_102
  ⟨lb, local_congruence_of_intertwining, period_lattice_transform, cl, transport_cartan_weight, al, uniform_matrix_estimate_of_arithmetic lb b.a b.polynomial_bound_of_canonical_heights period_lattice_transform al, infinite_place_of_weight_and_height b.a b.x b.height_bound_of_valuation_bounds b.l1 local_congruence_of_intertwining al, as, ju,
    matrix_filter_of_arithmetic_compatibility lb b.a b.x b.polynomial_bound_of_canonical_heights b.height_bound_of_valuation_bounds b.l1 b.exists_affine_fourth_power_repr period_lattice_transform local_congruence_of_intertwining al, mk,
    fun S => algebraic_polynomial_of_lie_height lb b.a b.x b.y.conj b.height_bound_of_valuation_bounds b.level_product_equiv b.l1 b.exists_square_decomposition_of_quartic b.exi_119 b.fin local_congruence_of_intertwining period_lattice_transform al b.uniform_bounds_of_certificates b.level_compatibility_of_galois_comparison S (mk S), analytic_estimate_of_local_identity b.aut b.a b.x,
    analytic_action_of_weight_hypotheses lb b.a b.x b.analytic_action_of_algebraic_data b.polynomial_bound_of_canonical_heights b.height_bound_of_valuation_bounds b.analytic_polynomial_of_lie_height_1 local_congruence_of_intertwining period_lattice_transform al b.dom b.aut b.closed_or_finite_span_obstruction b.den b.valuation_condition_of_heights b.imaginary_coordinates_transform, nb.1, nb.2⟩
theorem exists_map_of_commuting_action (f : ThetaLevelHypotheses k) (f' : ThetaLevelHypotheses (k + 1)) : NondegenerateThetaFrame (k + 1) :=
  have rel := arithmetic_of_filtration_integrability f.lb b.a b.x b.y b.l1 f.period_lattice_transform f.alg b.uniform_bounds_of_certificates b.two
  ⟨f', rel, polynomial_bound_of_height_data f'.lb b.a b.x b.y b.polynomial_bound_of_canonical_heights b.height_bound_of_valuation_bounds b.l1 b.min b.exists_generators_with_coordinate_ratios f'.mod b.level_compatibility_of_galois_comparison rel f'.eq_of_bottom_sequence f'.alg⟩
theorem commutator_invariant_under_normalizer (hk : 8 ≤ k) (f : ThetaLevelHypotheses k) (bounded_relation_complexity_of_section_coordinate : differentiable_function_integral_estimate.square_corner_number_field_condition) (hb : differentiable_function_integral_estimate.differential_data_point_height_bound) (lc : ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition k g (is_admissible_matrix.galois_equivariant_correspondence_growth.level_condition_1 g)) (S : DerivationEmbeddingInvariance)
    (reindex_sum_matrix : even_theta_relation_condition_1 S) (sz : even_theta_relations_condition_6 S) (exists_extension_matrix_data : even_theta_height_alternative S) (complex_of_rooted_direction_system : theta_relations_field_condition S) : theta_degree_condition_1 k S ∧ differential_coordinate_value k S := by
  have definable_formula_forall_of_reindex := theta_relation_of_height_hypotheses f.lb b.a b.x (valuation_bound_of_eight_le bounded_relation_complexity_of_section_coordinate hk) (number_field_of_growth b.a.l lc) (polynomial_estimate_of_embedding_weights hb (by omega)) b.exists_period_growth_index f.mod f.h_arg_13969 f.finite_set_condition_of_polynomial S (f.algebraic_condition_of_theta S) (f.spec S) reindex_sum_matrix sz exists_extension_matrix_data complex_of_rooted_direction_system
  refine ⟨definable_formula_forall_of_reindex, fun g M l a => ?_⟩
  have h3 := prime_power_modulus_comparison l
  have b := ((S.C a.B.D).base M l.1 h3).1
  obtain ⟨𝒯, m⟩ := (f.mod g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
  obtain ⟨ζ, z, s⟩ := f.spec S g M l a.r a.𝔲 a.𝒟 h3 a.B
  exact ⟨⟨𝒯, ζ, m, s, z, f.mem_of_iterate_smul_relation g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, definable_formula_forall_of_reindex g M l a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
end AlgebraicPolynomials
