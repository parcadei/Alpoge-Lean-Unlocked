import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.QuadraticGrowthSequence_M47429
import P.GrowthDualityHypotheses_M50038

namespace w_arith.V.number_field_polynomial_2
open w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1

structure HeightInductionHypotheses : Prop where
  core_criterion_2 : siegel_generator_iteration_bounds
  bounded : bombieri_lang_height_conjecture_1
  parameters : ∀ a, valuation_extension_polynomial_estimate a (power_growth_bound a)^[81]
  exists_finsupp_finite_place_exponents : weighted_order_bound.Moc_101.tower_local_absolute_value_condition
  exists_complementary_rank_minor : One.arithmetic_abs_bound
  minpoly : EffectiveHeightBounds.Moc_101.minpoly_coeff_height_bound_1
  adelic_height : has_negligible_height.height_approximation_condition_1
  quot : IntegralMatrixWitness quot_of_size_height_bound
  tangent : IntegralMatrixWitness effective_growth_condition_2
  root : IntegralMatrixWitness Lang_1.specialized_root_height_bound

structure AbsoluteValueDualityLaws : Prop where
  exists_finsupp_finite_place_exponents : MonotoneChainCompleteness.AbsoluteValueExtensionLaws
  dual : MonotoneChainCompleteness.adapted_derivation_basis
  valuation_implication : has_finite_bad_places → valuation_chart_cover_and_divisor_bounds

structure PolynomialComplementHypotheses : Prop where
  complement : vanishing_relation_or_matrix_point_bound
  linear_independence_matrix_criterion_1 : absolute_value_growth_of_local_condition
  mv_polynomial_theorem : hypersurface_condition
  polynomial_height_condition_holds_14 : arithmetic_scale_of_surjective_germ_embedding
  height_conjecture_reduction_holds : height_conjecture_reduction
  number_field_absolute_value_theorem_1 : evaluation_height_bound
  number_field_polynomial_bound_of_jet_space : coefficient_height_bound_4
  number_field_arithmetic_polynomial_condition : binary_polynomial_decomposition_of_place_bounds
  number_field_polynomial_theorem : coefficient_condition_1
  minimal_polynomial_theorem : arithmetic_polynomial_reduction
  rational_zero_criterion : has_rational_zero
  natural_number_theorem : number_field_polynomial_height_bound
  specialization_height_bound_holds : specialization_height_bound
  field_point_height_estimate : number_field_valuation_comparison_2
  number_field_valuation_of_dimension_bound : uniform_growth_of_height_and_specialization

structure ArithmeticPolynomialHypotheses : Prop where
  valuation_upper_bound_holds : valuation_upper_bound
  valuation_adjoin : local_valuation_of_polynomial_jets
  global_valuation_condition_holds_1 : adapted_basis_valuation_condition
  valuation_lower_bound_holds : valuation_lower_bound
  extension_height_bound_2 : height_bound_of_extension
  valuation_equality_condition_holds : valuation_equality_condition
  polynomial_absolute_value_2 : log_height_of_extension_laws
  valuation_height_bound_holds : adapted_basis_valuation_height_bound
  geometric_field_criterion : local_valuation_model_condition
  arithmetic_valuation_1 : has_finite_bad_places
  finite_place_condition_holds_5 : valuation_extension_of_uniform_error_bounds
  number_field_polynomial_principle_2 : valuation_growth_reduction
  number_field_log_theorem : vojta_conjecture_reduction

theorem polynomial_estimate_of_complement (t : GrowthDualityHypotheses) (k : HeightInductionHypotheses) (s : PolynomialComplementHypotheses) : degree_growth_exponent_condition :=
  s.specialization_height_bound_holds
    (s.minimal_polynomial_theorem k.minpoly t.reg t.extension t.mult t.adjoin
      (s.number_field_polynomial_theorem k.bounded t.reg t.mult s.polynomial_height_condition_holds_14
        (s.height_conjecture_reduction_holds k.core_criterion_2 k.bounded k.parameters t.extension t.above)
        (s.number_field_arithmetic_polynomial_condition t.reg t.extension t.mult s.mv_polynomial_theorem s.polynomial_height_condition_holds_14 t.lift t.basis
          (s.number_field_absolute_value_theorem_1 k.exists_finsupp_finite_place_exponents k.exists_complementary_rank_minor t.ball))
        (s.number_field_polynomial_bound_of_jet_space t.reg t.linear t.dependent)
        s.complement
        (s.linear_independence_matrix_criterion_1 k.exists_finsupp_finite_place_exponents)))
    (s.rational_zero_criterion k.core_criterion_2 k.bounded k.adelic_height k.quot k.tangent k.root) (s.natural_number_theorem t.mult)

theorem polynomial_condition_of_complement (t : GrowthDualityHypotheses) (k : HeightInductionHypotheses) (s : PolynomialComplementHypotheses) : dual_number_arithmetic_polynomial_condition :=
  ⟨s.field_point_height_estimate t.reg t.extension t.above t.dependent (polynomial_estimate_of_complement t k s), s.number_field_valuation_of_dimension_bound k.bounded (polynomial_estimate_of_complement t k s)⟩

theorem finset_and_core_of_polynomial_hypotheses (t : GrowthDualityHypotheses) (k : HeightInductionHypotheses) (k' : AbsoluteValueDualityLaws) (s : ArithmeticPolynomialHypotheses) (h : degree_growth_exponent_condition) :
    effective_vojta_with_index_bound ∧ vojta_bound_and_conjecture :=
  have transfer := s.extension_height_bound_2 k'.exists_finsupp_finite_place_exponents t.reg t.exists_local_hypersurface_presentation
  have exists_chart_for_parameter_fiber := s.valuation_equality_condition_holds k'.exists_finsupp_finite_place_exponents t.reg transfer
  have valuation_implication := k'.valuation_implication s.arithmetic_valuation_1
  s.number_field_log_theorem
    (s.finite_place_condition_holds_5 k'.exists_finsupp_finite_place_exponents k'.dual t.reg s.geometric_field_criterion valuation_implication (s.valuation_adjoin t.reg t.dependent) s.global_valuation_condition_holds_1
      (s.valuation_lower_bound_holds t.reg t.linear) exists_chart_for_parameter_fiber (s.polynomial_absolute_value_2 k'.exists_finsupp_finite_place_exponents t.reg t.linear transfer)
      (s.valuation_height_bound_holds k'.exists_finsupp_finite_place_exponents k.core_criterion_2 k.bounded k.root t.reg t.dependent transfer)
      (s.valuation_upper_bound_holds k'.exists_finsupp_finite_place_exponents t.reg t.linear t.dependent))
    h (s.number_field_polynomial_principle_2 k'.exists_finsupp_finite_place_exponents k'.dual s.geometric_field_criterion valuation_implication exists_chart_for_parameter_fiber)

end w_arith.V.number_field_polynomial_2
