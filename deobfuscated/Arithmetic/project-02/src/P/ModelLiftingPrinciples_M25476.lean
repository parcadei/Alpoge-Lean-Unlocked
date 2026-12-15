import P.Bounded_M15392

open w_arith.ValuedFieldExtensions_1

namespace w_arith.uniform_bombieri_lang

def parameter_control_of_graded_coefficients : Prop := differentiable_function_continuity_condition → ParameterFamilyControl

def field_degree_condition : Prop := differentiable_function_continuity_condition → ParameterFamilyControl → IntegralSymplecticAffineMap → atlas_function_eq_zero_on_charts

def valuation_comparison_principle : Prop := CosetPolynomialFamily → Dual

def natural_field_bound_condition : Prop := explicit_finite_place_condition → derivation_determinant_change_of_basis

def model_lifting_field_degree_bound : Prop := derivation_determinant_change_of_basis → valuation_parameter_condition

def natural_field_condition : Prop := CenteredValuation → pol_104 → valuation_direction_condition

def modular_independence_condition_2 : Prop := CenteredValuation → explicit_finite_place_condition → derivation_determinant_change_of_basis → sum_derivation_expression_identity → MatrixSplittingConditions → valuation_direction_condition → GradedCoefficientSystem

def ideal_height_condition_10 : Prop := differential_coordinates_and_integrality → CenteredValuation → mem_base_ring_of_valuation_tests → Dual → sum_derivation_expression_identity → valuation_parameter_condition → GradedCoefficientSystem → Bounded_1

def admissibility_core_hypothesis_1 : Prop := polynomial_chart_coordinate_space → ded_100

def valuation_extension_of_tangent_integrality : Prop := arithmetic_system_condition → differentiability_condition → ded_100 → valuation_subring_hypothesis → weighted_valuation_extension_condition_1

def field_size_condition : Prop := ded_100 → smooth_coordinate_value_derivative_formula

def field_size_bound_2 : Prop := ded_100 → RationalUltrascale → smooth_coordinate_value_derivative_formula → AffineChartSections

def field_size_condition_1 : Prop := sum_derivation_expression_identity → ded_100 → smooth_coordinate_value_derivative_formula → chart_derivative_sum_eq_value

def natural_field_condition_3 : Prop := derivation_determinant_change_of_basis → ded_100 → valuation_divisor_condition

def model_lifting_field_degree_condition : Prop := atlas_function_eq_zero_on_charts → frame_genus_sum_condition → derivation_determinant_change_of_basis → ded_100 → RationalUltrascale → valuation_subring_hypothesis → weighted_valuation_extension_condition_1 → smooth_coordinate_value_derivative_formula
    → AffineChartSections → chart_derivative_sum_eq_value → valuation_divisor_condition → bounded_polynomial_direction

def field_generator_bound_1 : Prop := derivation_intermediate_valuation_condition → explicit_finite_place_condition → Dual → matrix_family_continuity_condition → bombieri_lang_height_hypothesis → intermediate_field_embeds_complex → valuation_mem_of_independent_linear_combination → Closed_1 → ideal_valuation_condition_5

def field_characteristic_condition : Prop := derivation_intermediate_valuation_condition → explicit_finite_place_condition → Dual → matrix_family_continuity_condition → bombieri_lang_height_hypothesis → LocalPeriodChart → algebraicity_of_everywhere_regular_form → ideal_valuation_condition_5 → gram_form_cons_vanishing

def valuation_comparison_of_weighted_integral : Prop := derivation_intermediate_valuation_condition → explicit_finite_place_condition → Dual → vanishing_of_independent_coordinate_tests

def model_lifting_field_extension_bound : Prop := explicit_finite_place_condition → algebraicity_of_everywhere_regular_form → gram_form_cons_vanishing → vanishing_of_independent_coordinate_tests → valuation_ideal_condition

def field_dimension_bound : Prop := explicit_finite_place_condition → gram_form_cons_vanishing → vanishing_of_independent_coordinate_tests → PointSubgroupData

def field_exponent_bound : Prop := valuation_tuple_compatibility → valued_field_extension_condition_1 → valuation_condition_iff_differential_coordinates → PointSubgroupData → pluriform_regularity_criteria → ideal_valuation_condition

def model_lifting_field_growth_condition : Prop := parameter_size_condition_1 → derivation_intermediate_valuation_condition → valuation_tuple_compatibility → derivation_det_integral_valuation_condition → number_field_valuation_condition_27 → PointSubgroupData →
    pluriform_regularity_criteria → ideal_valuation_bound

structure SmoothCenterResolutionWithNormalizedGap : Prop where
  monomial : differential_coordinates_and_integrality
  equations : arithmetic_system_condition
  differentials : CosetPolynomialFamily
  parameters : parameter_size_condition_1
  trdeg : derivation_intermediate_valuation_condition
  centre : valuation_tuple_compatibility
  discrete : CenteredValuation
  mem_range_of_mem_all_dvr : mem_base_ring_of_valuation_tests
  dependent : pol_104
  chart_quotient_relations : polynomial_chart_coordinate_space
  prime_valuation_condition_13 : valued_field_extension_condition_1
  valued_field_algebra_criterion : derivation_det_integral_valuation_condition
  number_field_valuation_condition_holds_7 : valuation_condition_iff_differential_coordinates
  valuation_condition_of_model_lifting_1 : number_field_valuation_condition_27

structure ModelLiftingPrinciples : Prop where
  continuous_integrable : differentiable_function_continuity_condition
  parts : parameter_control_of_graded_coefficients
  change : IntegralSymplecticAffineMap
  d_skew_adjoint : field_degree_condition
  partition : frame_genus_sum_condition
  implicit : differentiability_condition
  matrix_submodule_structure : explicit_finite_place_condition
  dual : valuation_comparison_principle
  field_parameter_condition_2 : natural_field_bound_condition
  field_algebra_condition_12 : sum_derivation_expression_identity
  transport : matrix_family_continuity_condition
  extend : bombieri_lang_height_hypothesis
  embed : intermediate_field_embeds_complex
  complexify_polynomial : valuation_mem_of_independent_linear_combination
  natural_field_condition_2 : model_lifting_field_degree_bound
  split : MatrixSplittingConditions
  residueField : natural_field_condition
  residue : modular_independence_condition_2
  bounded : ideal_height_condition_10
  dual_integrality_2 : admissibility_core_hypothesis_1
  scale : RationalUltrascale
  multivariate_polynomial_condition_48 : valuation_subring_hypothesis
  stable_lift_of_double_jump : valuation_extension_of_tangent_integrality
  differential_expression : field_size_condition
  transition : field_size_bound_2
  field_index_condition : field_size_condition_1
  overlap : natural_field_condition_3
  field_index_condition_1 : model_lifting_field_degree_condition
  finite_place_valuation_condition_1 : field_generator_bound_1
  root : LocalPeriodChart
  abs_value_valuation_data : algebraicity_of_everywhere_regular_form
  wedge : field_characteristic_condition
  decompose : valuation_comparison_of_weighted_integral
  valuation_ideal_condition_holds : model_lifting_field_extension_bound
  valuation_condition_of_geometric_reduction : field_dimension_bound
  field_valuation_condition_8 : pluriform_regularity_criteria
  ideal_valuation_condition_holds : field_exponent_bound
  number_field_algebra_bound : model_lifting_field_growth_condition

theorem closed_of_separating_functions (bounded : Bounded_1) (field_index_condition_1 : bounded_polynomial_direction) : Closed_1 := by
  have step : ∀ p, (∀ p', p = p' + 1 → derivation_source_expression_vanishes p') → derivation_source_expression_vanishes p := fun p ih K _ _ t c y D _ hK hn hω _ =>
    (bounded K p t c y ih hK hn hω).elim fun X hX => field_index_condition_1 K X p t c y D hn hX.1 hX.2
  intro p
  induction p with
  | zero => exact step 0 fun _ h => absurd h (by omega)
  | succ p ih => exact step _ fun _ h => Nat.succ_injective h ▸ ih

theorem dyadic_derivation_of_model_lifting (i : SmoothCenterResolutionWithNormalizedGap) (s : ModelLiftingPrinciples) :
    ideal_valuation_condition_5 ∧ valuation_ideal_condition ∧ PointSubgroupData ∧ ideal_valuation_condition ∧ ideal_valuation_bound := by
  have continuous_integrable : differentiable_function_continuity_condition := s.continuous_integrable
  have parts : ParameterFamilyControl := s.parts continuous_integrable
  have change : IntegralSymplecticAffineMap := s.change
  have d_skew_adjoint : atlas_function_eq_zero_on_charts := s.d_skew_adjoint continuous_integrable parts change
  have partition : frame_genus_sum_condition := s.partition
  have implicit : differentiability_condition := s.implicit
  have matrix_submodule_structure : explicit_finite_place_condition := s.matrix_submodule_structure
  have dual : Dual := s.dual i.differentials
  have field_parameter_condition_2 : derivation_determinant_change_of_basis := s.field_parameter_condition_2 matrix_submodule_structure
  have field_algebra_condition_12 : sum_derivation_expression_identity := s.field_algebra_condition_12
  have transport : matrix_family_continuity_condition := s.transport
  have extend : bombieri_lang_height_hypothesis := s.extend
  have embed : intermediate_field_embeds_complex := s.embed
  have complexify_polynomial : valuation_mem_of_independent_linear_combination := s.complexify_polynomial
  have natural_field_condition_2 : valuation_parameter_condition := s.natural_field_condition_2 field_parameter_condition_2
  have split : MatrixSplittingConditions := s.split
  have residueField : valuation_direction_condition := s.residueField i.discrete i.dependent
  have residue : GradedCoefficientSystem := s.residue i.discrete matrix_submodule_structure field_parameter_condition_2 field_algebra_condition_12 split residueField
  have bounded : Bounded_1 := s.bounded i.monomial i.discrete i.mem_range_of_mem_all_dvr dual field_algebra_condition_12 natural_field_condition_2 residue
  have dual_integrality_2 : ded_100 := s.dual_integrality_2 i.chart_quotient_relations
  have scale : RationalUltrascale := s.scale
  have multivariate_polynomial_condition_48 : valuation_subring_hypothesis := s.multivariate_polynomial_condition_48
  have stable_lift_of_double_jump : weighted_valuation_extension_condition_1 := s.stable_lift_of_double_jump i.equations implicit dual_integrality_2 multivariate_polynomial_condition_48
  have differential_expression : smooth_coordinate_value_derivative_formula := s.differential_expression dual_integrality_2
  have transition : AffineChartSections := s.transition dual_integrality_2 scale differential_expression
  have field_index_condition : chart_derivative_sum_eq_value := s.field_index_condition field_algebra_condition_12 dual_integrality_2 differential_expression
  have overlap : valuation_divisor_condition := s.overlap field_parameter_condition_2 dual_integrality_2
  have field_index_condition_1 : bounded_polynomial_direction := s.field_index_condition_1 d_skew_adjoint partition field_parameter_condition_2 dual_integrality_2 scale multivariate_polynomial_condition_48 stable_lift_of_double_jump differential_expression
    transition field_index_condition overlap
  have closed : Closed_1 := closed_of_separating_functions bounded field_index_condition_1
  have finite_place_valuation_condition_1 : ideal_valuation_condition_5 := s.finite_place_valuation_condition_1 i.trdeg matrix_submodule_structure dual transport extend embed complexify_polynomial closed
  have root : LocalPeriodChart := s.root
  have abs_value_valuation_data : algebraicity_of_everywhere_regular_form := s.abs_value_valuation_data
  have wedge : gram_form_cons_vanishing := s.wedge i.trdeg matrix_submodule_structure dual transport extend root abs_value_valuation_data finite_place_valuation_condition_1
  have decompose : vanishing_of_independent_coordinate_tests := s.decompose i.trdeg matrix_submodule_structure dual
  have valuation_ideal_condition_holds : valuation_ideal_condition := s.valuation_ideal_condition_holds matrix_submodule_structure abs_value_valuation_data wedge decompose
  have valuation_condition_of_geometric_reduction : PointSubgroupData := s.valuation_condition_of_geometric_reduction matrix_submodule_structure wedge decompose
  have field_valuation_condition_8 : pluriform_regularity_criteria := s.field_valuation_condition_8
  have ideal_valuation_condition_holds : ideal_valuation_condition := s.ideal_valuation_condition_holds i.centre i.prime_valuation_condition_13 i.number_field_valuation_condition_holds_7 valuation_condition_of_geometric_reduction
    field_valuation_condition_8
  have number_field_algebra_bound : ideal_valuation_bound := s.number_field_algebra_bound i.parameters i.trdeg i.centre i.valued_field_algebra_criterion
    i.valuation_condition_of_model_lifting_1 valuation_condition_of_geometric_reduction field_valuation_condition_8
  exact ⟨finite_place_valuation_condition_1, valuation_ideal_condition_holds, valuation_condition_of_geometric_reduction, ideal_valuation_condition_holds, number_field_algebra_bound⟩

end w_arith.uniform_bombieri_lang
