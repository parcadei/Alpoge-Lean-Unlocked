import P.OneLeValuationOfIntegralRatios_M04462

noncomputable section

open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B

namespace ProjectiveVarieties_1.C

def multivariate_polynomial_condition_100 : Prop := bounded_product_principle fun Γ _ _ _ _ G => ∀ n d m e, GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ d → GeometricallyPrimeLinearPresentation Γ m → GeometricallyPrimeLinearPresentation Γ e →
  (DefinableFormula Γ fun z => is_prime_on_bounded_degree_products (e z) (G z)) ∧ DefinableFormula Γ fun z => polynomial_family_degree_condition (n z) (d z) (m z) (e z) (G z)

def definable_arithmetic_tuple_condition : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), GeometricallyPrimeLinearPresentation Γ E →
  GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ p → complex_coordinate_condition Γ y → complex_coordinate_condition Γ τ → DefinableFormula Γ fun a => arithmetic_tuple_condition (E a) (b a) (y a) (τ a)

def polynomial_relation_condition_70 : Prop := valuation_derivation_principle fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), GeometricallyPrimeLinearPresentation Γ p → complex_coordinate_condition Γ τ →
  DefinableFormula Γ fun z => polynomial_family_value_condition (D z).n (k z) (D z).G (D z).y (τ z)

structure SharpConductorHypotheses : Prop extends ArithmeticAtlasHypotheses, EffectiveHeightTransferHypotheses where
  ideal_field_condition_2 : homogeneous_linear_nonvanishing_condition
  conductor : SzpiroConjectureSharp_1
  is_smooth_iff : intermediate_field_valuation_extension_condition_3
  intermediate_valuation_condition_42 : witt_lift_valuation_extension_condition
  finite_field_condition_11 : intermediate_field_valuation_condition_11
  number_field_matrix_condition_14 : right_inverse_with_bounded_entries
  number_field_ideal_condition_5 : dedekind_valuation_hypothesis_1
  computability_condition_14 : number_field_ideal_hypothesis_1
  number_field_condition_3 : log_height_bound_of_bounded_family_relation
  intermediate_valuation_condition_60 : valuation_bound_condition_5
  finite_field_condition_10 : finite_fiber_dedekind_condition
  finite_prime_condition_9 : dedekind_field_condition_8
  exists_quotient_derivation_det : is_local_equation_pair
  height_one_condition : automorphism_eq_of_ratio_constraints
  polynomial_valuation_condition_holds_4 : specialized_root_with_unit_values
  polynomial_valuation_condition_63 : etale_solutions_and_general_type
  traceDual : SmoothHypersurfaces_1.dedekind_extension_property
  hull : SmoothHypersurfaces_1.LieWeightReduction
  level : UniformPoints_1.GeneralPosition_1.Bounded_1
  maps : UniformPoints_1.GeneralPosition_1.PrimitiveElementPresentation

structure PolynomialExtensionAxioms : Prop extends EffectiveLevelHypotheses where
  auxiliary_polynomial_condition_5 : mv_polynomial_relation_hypothesis
  polynomial_family_condition_6 : mv_polynomial_data_condition
  multivariate_polynomial_condition_23 : definable_polynomial_family_and_degree_bounds

structure WeightedGaugeConstruction : Prop where
  gauge : SharpConductorHypotheses → WeightedRingFiltration
  dedekind_of_filtration : SharpConductorHypotheses → WeightedRingFiltration → dedekind_field_bound_4
  genus_bound_4 : SharpConductorHypotheses → homogeneous_representation_of_valuation_ratios
  dedekind_of_filtration_and_valuation : SharpConductorHypotheses → WeightedRingFiltration → homogeneous_representation_of_valuation_ratios → polynomial_family_degree_of_variable_powers
  prime_of_polynomial_data : SharpConductorHypotheses → primality_iff_polynomial_family_condition
  polynomial_criterion : PolynomialExtensionAxioms → multivariate_polynomial_condition_100
  finite_condition_of_polynomial_data : PolynomialExtensionAxioms → definable_arithmetic_tuple_condition
  finite_index_criterion_5 : PolynomialExtensionAxioms → polynomial_relation_condition_70
  polynomial_of_finite_conditions : PolynomialExtensionAxioms → multivariate_polynomial_condition_100 → definable_arithmetic_tuple_condition → polynomial_relation_condition_70 → modular_divisibility_predicate_condition exists_arithmetic_tuple_for_polynomial_family
  finite_valuation_of_polynomial_data : SharpConductorHypotheses → number_field_integrality_hypothesis_2 → ideal_norm_hypothesis
  finite_field_condition_of_polynomial_data_2 : SharpConductorHypotheses → arithmetic_tuple_iff_exists_preimage
  abs_value_of_polynomial_data : SharpConductorHypotheses → bilinear_column_sum_valuation_condition
  finite_field_criterion_5 : SharpConductorHypotheses → dedekind_extension_bound_2
  finite_number_field_data : SharpConductorHypotheses → dedekind_prime_bound
  valuation_of_polynomial_data_1 : SharpConductorHypotheses → arithmetic_divisor_condition
  monotone_chain_completeness_1 : SharpConductorHypotheses → valuation_unit_test_condition → dedekind_field_bound_4 → primality_iff_polynomial_family_condition → ideal_norm_hypothesis → arithmetic_tuple_iff_exists_preimage → dedekind_extension_bound_2 → arithmetic_divisor_condition → E.MonotoneChainCompleteness exists_arithmetic_tuple_for_polynomial_family
  log_bound_of_number_field_data : SharpConductorHypotheses → polynomial_family_degree_of_variable_powers → primality_iff_polynomial_family_condition → arithmetic_tuple_iff_exists_preimage → prime_spectrum_condition → dedekind_prime_bound → arithmetic_divisor_condition → has_primitive_code exists_arithmetic_tuple_for_polynomial_family → dedekind_ideal_bound_2
  height_one_criterion_2 : SharpConductorHypotheses → polynomial_family_with_valuation_bounds
  ideal_of_log_and_height_one : SharpConductorHypotheses → dedekind_ideal_bound_2 → polynomial_family_with_valuation_bounds → bounded_polynomial_ideal_of_point_transfer
  finite_ideal_family : SharpConductorHypotheses → bounded_polynomial_ideal_of_point_transfer → arithmetic_local_condition
  ideal_index_condition : SharpConductorHypotheses → function_field_aut_card_bound
  intermediate_field_condition_82 : SharpConductorHypotheses → integral_arithmetic_bound
  intermediate_valuation_criterion_3 : SharpConductorHypotheses → intermediate_field_family_card_bound
  effective : SharpConductorHypotheses → bounded_polynomial_ideal_of_point_transfer → arithmetic_local_condition → function_field_aut_card_bound → integral_arithmetic_bound → intermediate_field_family_card_bound → point_set_with_small_value_inclusion.residue_model_polynomial_vector_condition
  inst : SharpConductorHypotheses → point_set_with_small_value_inclusion.shafarevich_variety_condition

theorem polynomial_system_of_valuation_bounds (o : SharpConductorHypotheses) (f : PolynomialExtensionAxioms) (q : WeightedGaugeConstruction) (matrix_transform_bound_mono_1 : E.polynomial_degree_condition) (h_loc_4828 : valuation_unit_test_condition) (h_arg_615 : number_field_integrality_hypothesis_2)
    (h_arg_12817 : prime_spectrum_condition) : point_set_with_small_value_inclusion.residue_model_polynomial_vector_condition :=
  have h_loc_19046 := q.gauge o
  have h_loc_17189 := q.dedekind_of_filtration o h_loc_19046
  have h_loc_22663 := q.genus_bound_4 o
  have h_loc_2711 := q.dedekind_of_filtration_and_valuation o h_loc_19046 h_loc_22663
  have h_loc_23655 := q.prime_of_polynomial_data o
  have h_loc_14177 := q.polynomial_criterion f
  have h_loc_12589 := q.finite_condition_of_polynomial_data f
  have h_loc_2469 := q.finite_index_criterion_5 f
  have h_loc_18519 := q.polynomial_of_finite_conditions f h_loc_14177 h_loc_12589 h_loc_2469
  have h_loc_12766 := q.finite_valuation_of_polynomial_data o h_arg_615
  have h_loc_5476 := q.finite_field_condition_of_polynomial_data_2 o
  have h_loc_23947 := q.finite_field_criterion_5 o
  have h_loc_935 := q.finite_number_field_data o
  have h_loc_14207 := q.valuation_of_polynomial_data_1 o
  have h_loc_23774 := q.monotone_chain_completeness_1 o h_loc_4828 h_loc_17189 h_loc_23655 h_loc_12766 h_loc_5476 h_loc_23947 h_loc_14207
  have h_loc_10476 := matrix_transform_bound_mono_1 _ h_loc_18519 h_loc_23774
  have h_loc_16185 := q.log_bound_of_number_field_data o h_loc_2711 h_loc_23655 h_loc_5476 h_arg_12817 h_loc_935 h_loc_14207 h_loc_10476
  have h_loc_1071 := q.height_one_criterion_2 o
  have h_loc_12453 := q.ideal_of_log_and_height_one o h_loc_16185 h_loc_1071
  have h_loc_6325 := q.finite_ideal_family o h_loc_12453
  have h_loc_10569 := q.ideal_index_condition o
  have h_loc_12767 := q.intermediate_field_condition_82 o
  have h_loc_5395 := q.intermediate_valuation_criterion_3 o
  have h_loc_7780 := q.effective o h_loc_12453 h_loc_6325 h_loc_10569 h_loc_12767 h_loc_5395
  h_loc_7780

end ProjectiveVarieties_1.C
