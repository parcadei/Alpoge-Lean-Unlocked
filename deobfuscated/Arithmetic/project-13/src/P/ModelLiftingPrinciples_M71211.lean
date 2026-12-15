import P.ValuativeRankOneBounds_M81933
import P.Height_M59597
import P.PowLeGeneratorStep_M32267
import P.MatrixChoicePrinciples_M63413
import P.ArithmeticPolynomialBoundHolds_M92762
import P.ExistsSiegelCombinationMatrix_M16263
import P.EffectiveFormBoundMono_M17998
import P.EffectiveFormBoundMono_M46469
import P.ValuationEqExpNegOfOrderEq_M07078
import P.AbsoluteValueExtensionEstimate_M17868
import P.ExistsIndependentMinor_M92969
import P.MulPowLePowHundred_M15184
import P.EffectiveFormBoundMono_M26164
import P.NumberFieldPolynomialConditionHolds_M21622

namespace w_arith.FixedDegree_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.Variants_1 w_arith.Variants_1.PrimeFamilyCompatibility w_arith.AllDegreesForm_1
  w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.RelativeForm_1

structure ModelLiftingPrinciples : Prop where
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : witt_complexity_transfer
  algebra : arithmetic_polynomial_system
  wide : symplectic_polynomial_condition
  truncated_geometric_transform : arithmetic_generator_condition
  input : polynomial_size_arithmetic_bound
  chain : arithmetic_relation_condition_2
  witt_auxiliary_polynomial_of_char_p : multivariate_polynomial_of_frame_conditions
  specialize_option_vars : CharacteristicPhaseAction
  linear : exists_auxiliary_matrix
  inverse : polynomial_inverse_mod_high_degree
  eq_zero_of_grid_vanishing : polynomial_vanishing_hypothesis
  exists_universal_chart_overlap : phase_action_mv_polynomial_hypothesis
  normal : polynomial_weight_of_phase_action
  exists_chart_for_parameter_fiber : polynomial_homogeneity_of_phase_action
  matrix_entry_poly : phase_action_polynomial_atlas_condition
  finite_encoding_criterion : shifted_hom_congruence_condition
  exists_uniform_bound_of_induction : absolute_value_growth_of_degree_bound
  plain : absolute_value_condition_of_height_conjecture
  kinds : rank_one_absolute_value_product_condition
  absolute_value_condition_70 : uniform_absolute_value_bound_3
  decomposition : absolute_value_comparison_1
  exists_bounded_multiplicities : fixed_degree_place_criterion
  small : absolute_value_condition_of_polynomial_bounds
  step : relative_abc_fixed_degree_reduction
  exists_supported_symplectic_reduction : number_field_height_bound_condition

theorem absolute_value_condition_of_model_lifting (s : ModelLiftingPrinciples) : rank_one_number_field_absolute_value_condition := by
  have leaf : ∀ {P}, IntegralMatrixWitness P → P (hom_congruence_of_trace_nondegenerate 0 1) := fun h => h 0 _ _ (siegel_generator_step_of_iterate_gap (i := 0) core_criterion_2)
  have clear := local_taylor_congruence.polynomial_identity_holds_2 growth_duality
  have span := SeparatingFormFamily.witt_evaluation_submodule_laws
  have den := IntegralVariants.arithmetic_comparison_principle_holds ideal_estimate_linear_independence
  have lin := s.linear s.specialize_option_vars
  exact s.small number_field_extension_property_4 core_criterion_2 span (s.witt_auxiliary_polynomial_of_char_p coordinate_height_1 period_index_condition_holds)
    (s.exists_uniform_bound_of_induction span lin (s.exists_universal_chart_overlap span lin s.eq_zero_of_grid_vanishing) (s.normal span s.specialize_option_vars lin s.inverse)
      (s.exists_chart_for_parameter_fiber span s.specialize_option_vars lin) s.matrix_entry_poly _ (s.finite_encoding_criterion span core_criterion_2 fun a =>
        natural_parameter_bound clear MultivariatePolynomialCoefficients.elim a _ _ (siegel_generator_step_of_iterate_gap (i := 0) core_criterion_2)))
    (s.plain bombieri_lang_height_conjecture_holds_1)
    (s.exists_bounded_multiplicities core_criterion_2 bombieri_lang_height_conjecture_holds_1 den (leaf IntegralMatrixEstimates.effective_coset_integral_matrix) One.exists_small_separating_set
      (s.kinds (absolute_value_reduction_holds number_field_independence_condition_holds) (log_bound_of_ideal_estimate_1 ideal_estimate_linear_independence))
          (s.absolute_value_condition_70 den) s.decomposition)
    (s.chain number_field_extension_property_4 core_criterion_2 den bombieri_lang_height_conjecture_holds_1 (leaf growth_bound_lift.2.2)
        (leaf IntegralMatrixEstimates.integral_matrix_witness_for_polynomial_condition)
      (leaf IntegralMatrixEstimates.effective_coset_integral_matrix) (s.input span clear)
      (s.truncated_geometric_transform number_field_extension_property_4 core_criterion_2 (polynomial_height_condition_holds_3 number_field_independence_condition_holds)
          (leaf IntegralMatrixEstimates.number_field_polynomial_integral_matrix_witness)
        (s.wide number_field_extension_property_4 core_criterion_2 (leaf (arithmetic_polynomial_condition_1 arithmetic_polynomial_condition_holds_3)))
        (s.algebra growth_duality span (s.tangent_finrank_eq_trdeg_of_adjoin_eq_top span))))

theorem abc_relative_fixed_degree (s : ModelLiftingPrinciples) : AbcRelativeFixedDegree_1 :=
  have fibre := DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2
  s.exists_supported_symplectic_reduction number_field_extension_property_4 core_criterion_2 (effective_coset_condition_holds polynomial_relation_condition_1.mat_100)
    (fun d => factorial_growth_transfer_holds d _ _ (siegel_generator_step_of_iterate_gap (i := 2) core_criterion_2) (property_of_integral_matrix_witness fibre d fibre.root 1)
      (polynomial_estimate_shift fibre d 0))
    number_field_elimination_condition_holds (s.step number_field_extension_property_4 core_criterion_2 derivation_basis_indexed_by_triple_card
      (fun d => arithmetic_polynomial_bound_holds_4 has_integral_solution_holds d _ _ (siegel_generator_step_of_iterate_gap (i := 2) core_criterion_2)
          (property_of_integral_matrix_witness fibre d fibre.height 1)
        (polynomial_estimate_shift fibre d 0))
      number_field_polynomial_condition_holds_18 number_field_elimination_condition_holds
      (absolute_value_bound_of_places ⟨absolute_value_bound_condition_holds_2, arithmetic_absolute_value_bound_holds, absolute_value_compatibility_of_extension, absolute_height_condition_holds_5, number_field_absolute_value_condition_holds_1,
          absolute_value_comparison_holds, modular_matrix_weight,
        ParameterFamilyControl.absolute_value_field_condition_holds, ParameterFamilyControl.absolute_value_of_galois_model, place_absolute_value_condition_holds⟩) (absolute_value_condition_of_model_lifting s))

end w_arith.FixedDegree_1
