import P.ArithmeticPolynomialPrinciple_M35633
import P.LogarithmicComplexityEstimate_M90569
import P.HeightParameterEstimate_M08205
import P.ArithmeticPolynomialPrinciple_M18308

namespace w_arith.V.number_field_polynomial_2
open w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
open AbcStatement_1 (tower_1)

theorem finite_valuation_criterion_5 : local_log_sum_error_transfer :=
  have k := absolute_value_duality_laws
  have transfer := extension_height_bound_2 k.exists_finsupp_finite_place_exponents growth_duality_hypotheses_of_size_bounds.reg growth_duality_hypotheses_of_size_bounds.exists_local_hypersurface_presentation
  finite_place_condition_holds_5 k.exists_finsupp_finite_place_exponents k.dual growth_duality_hypotheses_of_size_bounds.reg geometric_field_criterion (k.valuation_implication arithmetic_valuation_1)
    (valuation_adjoin growth_duality_hypotheses_of_size_bounds.reg growth_duality_hypotheses_of_size_bounds.dependent) global_valuation_condition_holds_1 (valuation_lower_bound_holds growth_duality_hypotheses_of_size_bounds.reg growth_duality_hypotheses_of_size_bounds.linear)
    (valuation_equality_condition_holds k.exists_finsupp_finite_place_exponents growth_duality_hypotheses_of_size_bounds.reg transfer) (polynomial_absolute_value_2 k.exists_finsupp_finite_place_exponents growth_duality_hypotheses_of_size_bounds.reg growth_duality_hypotheses_of_size_bounds.linear transfer)
    (valuation_height_bound_holds k.exists_finsupp_finite_place_exponents height_induction_hypotheses.core_criterion_2 height_induction_hypotheses.bounded height_induction_hypotheses.root growth_duality_hypotheses_of_size_bounds.reg growth_duality_hypotheses_of_size_bounds.dependent transfer)
    (valuation_upper_bound_holds k.exists_finsupp_finite_place_exponents growth_duality_hypotheses_of_size_bounds.reg growth_duality_hypotheses_of_size_bounds.linear growth_duality_hypotheses_of_size_bounds.dependent)

theorem real_log_estimate_8 : effective_vojta_with_iterated_growth := by
  have root : EffectiveForm_1.Lang_1.specialized_root_height_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] := height_induction_hypotheses.root 0 _ _ ⟨(height_induction_hypotheses.core_criterion_2 0).1, fun _ => le_rfl⟩
  have frames := FieldPointFunctor.arithmetic_polynomial_principle
  unfold FieldPointFunctor.dual_number_arithmetic_polynomial_condition at frames
  have h := finite_valuation_criterion_5 _ _ (logarithmic_complexity_estimate height_induction_hypotheses.bounded root frames)
  beta_reduce at h
  unfold effective_vojta_with_iterated_growth combined_growth_factorial_bound
  exact effective_vojta_combined_bound (X := fun g j => tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] g (valuation_index_bound g j) + 1) ^ 5))
    (Z := fun g _ => tower_1 3 (submodule_dimension_bound_of_span g 3)) (T := fun g _ => tower_1 4 (submodule_dimension_bound_of_span g 4)) h

theorem finite_place_criterion_3 : finite_exceptional_set_condition :=
  have atlas := arithmetic_valuation_condition_holds_4 number_field_extension_property_6 exists_affine_generators scheme_condition_holds
    (finite_place_bound_holds_1 scheme_condition_holds)
  have poly := place_compatibility_holds absolute_value_extension_laws_1
  vojta_bound_of_local_arithmetic absolute_value_extension_laws_1 atlas
    (finite_set_bound_reduction_holds (valuative_independence valuation_comparison_holds_1 exists_trace_polynomial) atlas absolute_value_duality_laws.dual
      valuation_center_exists) absolute_value_duality_laws.dual scheme_valuation_approximation number_field_extension_condition_holds poly
    (valuation_extension_condition_holds_5 absolute_value_extension_laws_1 poly clear_local_denominators) local_arithmetic_condition_holds vojta_conjecture_holds.2
    (c := fun g => combined_growth_factorial_bound g g) real_log_estimate_8.vojta_bounds_diagonal

theorem finite_number_field_condition_holds : finite_number_field_condition_6 :=
  finite_number_field_of_local_conditions (local_norm_bound_1 absolute_value_extension_laws_1) local_arithmetic_condition_holds
    (local_degree absolute_value_extension_laws_1) finite_place_criterion_3

end w_arith.V.number_field_polynomial_2
