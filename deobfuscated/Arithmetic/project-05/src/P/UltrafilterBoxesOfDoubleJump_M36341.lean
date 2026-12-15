import P.PrimePowerWindowIterateJump_M77791
import P.NumberFieldExtensionConditionHolds_M53104
import P.EvalSpecialise_M91254
import P.BoundedLinearForm_M49300
import P.AlgOfSizeMono_M06204
import P.AlgOfSizeCompEquiv_M11779
import P.LogLeAddLogOfLeMul_M09636
import P.FiniteDerivationApply_M30187
import P.IndependentEvaluationCriterion_M31028
import P.EffectiveFormBoundMono_M38947
import P.ResidueCongrMul_M14876
import P.EffectiveFormBoundMono_M29056
import P.HeightEstimateOfGrowthDuality_M97201
import P.SmoothPresentationDescent_M83009
import P.DegreeCoeffBoundVariable_M94520
import P.FiniteDerivationApply_M47601
import P.ExistsRationalDerivationEigenvalue_M76361

namespace w_arith.NatBounds.LogCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1

theorem ultrafilter_boxes_of_double_jump : UltrafilterBoxFamily (w_arith.V.EffectiveForm_1.jump_1^[2] vojtaConst_1) :=
  have exists_bihomogeneous_coordinates := w_arith.NatBounds.GeneratedCotangent_1.stable_lift_family vojtaConst_1 fun _ => le_rfl
  exists_absolute_value _ _ (prime_power_window_iterate_jump_1 1 2) (growth_duality_hypotheses_of_size_bounds 1) (Pol_100.integral_size_bound_1 _ _ (positive_index_computation 1) exists_bihomogeneous_coordinates.1 exists_bihomogeneous_coordinates.2.2.2.1)

theorem polynomial_estimate_of_iterated_jump (j : ℕ) (h : 4 < j) : finite_place_system_height_bound (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  absolute_value_equivalence _ _ (prime_power_window_iterate_jump_1 4 j h) (growth_duality_hypotheses_of_size_bounds 4) (absolute_value_condition_holds_9 _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (growth_duality_lift_holds _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (absolute_value_condition_holds_1 _ _ _ (prime_power_window_iterate_jump_1 2 3) (prime_power_window_iterate_jump_1 3 4) (growth_duality_hypotheses_of_size_bounds 2) ultrafilter_boxes_of_double_jump (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2)))

theorem polynomial_control_of_iterated_jump (j : ℕ) (h : 4 < j) : sum_neg_log_eval_le_system_height (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  absolute_value_bound_27 _ _ (prime_power_window_iterate_jump_1 4 j h) (growth_duality_hypotheses_of_size_bounds 4) (absolute_value_condition_holds_9 _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (growth_duality_lift_holds _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (absolute_value_bounded _ _ _ (prime_power_window_iterate_jump_1 2 3) (prime_power_window_iterate_jump_1 3 4) (growth_duality_hypotheses_of_size_bounds 2) ultrafilter_boxes_of_double_jump (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2)))

theorem effective_faltings_coset_estimate_2 : polynomial_degree_bounds (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1)) ∧
    polynomial_height_bounds (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1)) :=
  height_estimate_of_growth_duality _ _ (prime_power_window_iterate_jump_1 6 7) (growth_duality_hypotheses_of_size_bounds 6) (absolute_value_estimate_1 _ _ (prime_power_window_iterate_jump_1 1 6) (growth_duality_hypotheses_of_size_bounds 1))
    (number_field_absolute_value_condition_11 polynomial_arithmetic_criterion _ _ (prime_power_window_iterate_jump_1 1 6).1 (growth_duality_hypotheses_of_size_bounds 1) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 1 6) (growth_duality_hypotheses_of_size_bounds 1)))
    (polynomial_estimate_of_iterated_jump 6 (by norm_num)) (polynomial_control_of_iterated_jump 6 (by norm_num))
    (normalized_abs_value _ _ (prime_power_window_iterate_jump_1 5 6) (growth_duality_hypotheses_of_size_bounds 5) (growth_duality_lift_holds _ _ (prime_power_window_iterate_jump_1 1 5) (growth_duality_hypotheses_of_size_bounds 1))
      (polynomial_control_of_iterated_jump 5 (by norm_num)))
    (subfield_comparison_holds intermediate_field_condition_holds_7 _ _ (log_cotangent_criterion vojtaConst_1 _
      ⟨prime_power_window_vojta_const, fun b => prime_power_window_vojta_const.iterate_jump_le_add 4 2 b⟩
      w_arith.NatBounds.GeneratedCotangent_1.stable_lift_family Field.absolute_height_condition_holds_3 w_arith.VojtaEffective_1.uniform_vojta_faltings_bounds))

theorem faltings_coset_bound_of_jump :
    finite_place_height_discriminant_bound (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1)) :=
  number_field_absolute_value_bound_30 (polynomial_absolute_value_comparison number_field_valuation_condition_2 polynomial_arithmetic_criterion) _ _ _ (prime_power_window_iterate_jump_1 5 6) (prime_power_window_iterate_jump_1 6 7) (growth_duality_hypotheses_of_size_bounds 5)
    (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 5 6) (growth_duality_hypotheses_of_size_bounds 5))
    (number_field_valuation_test_holds number_field_valuation_condition_2 _ _ (prime_power_window_iterate_jump_1 1 5).1 (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 1 5) (growth_duality_hypotheses_of_size_bounds 1)))
    (number_field_valuation_bound_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) _ _ (prime_power_window_iterate_jump_1 1 5) (growth_duality_hypotheses_of_size_bounds 1)) (valuation_condition_of_iterate_jump 5 (by norm_num))
    (generation_number_field_valuation_condition _ _ (prime_power_window_iterate_jump_1 1 5) (growth_duality_hypotheses_of_size_bounds 1)) (absolute_value_estimate_1 _ _ (prime_power_window_iterate_jump_1 1 5) (growth_duality_hypotheses_of_size_bounds 1))
    (polynomial_estimate_of_iterated_jump 5 (by norm_num))

theorem uniform_polynomial_bounds_hold : uniform_polynomial_bounds_2 := polynomial_absolute_value_multiplicative polynomial_arithmetic_criterion

end w_arith.NatBounds.LogCotangent_1
