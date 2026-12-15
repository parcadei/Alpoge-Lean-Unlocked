import P.AbelianFiniteSetBound_M95071
import P.NumberFieldValuationCondition_M08280
import P.MapMemSpanRange_M19236
import P.NumberFieldValuationConditionValid_M24059
import P.BaseBoundPrimePowerWindow_M43457
import P.AddTwoLeMajorant_M25722
import P.MvPolynomialMulBoundedAdd_M50436
import P.EffectiveFormBoundMono_M50778
import P.AevalSmulOfIsHomogeneous_M03754
import P.FiniteDerivationApply_M13118
import P.AlgOfSizeMapOfInjective_M50432
import P.NormalizedValuationConditionHolds_M25098
import P.MaxEntryValuationLtInverseBound_M33668
import P.ValuedPointConditionHolds_M68538
import P.TangentMinorCrossIdentity_M12758
import P.AlgOfSizeMono_M41340
import P.ExceptionalMono_M77211
import P.MapAevalInt_M39885

namespace w_arith.NatBounds.LogCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1

theorem prime_power_window_iterate_jump_1 (i j : ℕ) (h : i < j := by norm_num) :
    theta_locus_at 1 (w_arith.V.EffectiveForm_1.jump_1^[i] vojtaConst_1) (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  lift_iterate_jump_1 h

theorem positive_index_computation (j : ℕ) (h : 0 < j := by norm_num) : theta_locus_at 1 vojtaConst_1 (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) := by
  have := prime_power_window_iterate_jump_1 0 j h
  rwa [Function.iterate_zero_apply] at this

theorem growth_duality_hypotheses_of_size_bounds (i : ℕ) (h : 0 < i := by norm_num) : GrowthDualityHypotheses (w_arith.V.EffectiveForm_1.jump_1^[i] vojtaConst_1) :=
  stable_lift_family_jump _ fun b => by
    have := (positive_index_computation i h).2 b
    rwa [Function.iterate_one] at this

theorem valuation_condition_of_iterate_jump (j : ℕ) (h : 3 < j) : integral_coordinate_derivation_witnesses (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  have eq_zero_of_grid_vanishing := local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2)
  valued_point_condition_holds number_field_valuation_condition_valid valuation_subgroup_exists _ _ (prime_power_window_iterate_jump_1 3 j h) (growth_duality_hypotheses_of_size_bounds 3) (absolute_value_comparison_of_theta_locus _ _ (prime_power_window_iterate_jump_1 1 3) (growth_duality_hypotheses_of_size_bounds 1))
    (place_bound_holds_1 fiber_difference_mem number_field_valuation_condition_valid _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) eq_zero_of_grid_vanishing)
    (normalized_valuation_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) eq_zero_of_grid_vanishing) (lifted_polynomial_growth_1 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) eq_zero_of_grid_vanishing)

theorem vojta_iterate_coset_bound :
    extension_degree_and_log_height_bounds (w_arith.V.EffectiveForm_1.jump_1^[6] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[6] vojtaConst_1)) :=
  local_valuation_estimate_2 _ _ _ (prime_power_window_iterate_jump_1 4 5) (prime_power_window_iterate_jump_1 5 6) (growth_duality_hypotheses_of_size_bounds 4) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 4 5) (growth_duality_hypotheses_of_size_bounds 4))
    (number_field_valuation_test_holds number_field_valuation_condition_2 _ _ (prime_power_window_iterate_jump_1 1 4).1 (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1)))
    (number_field_valuation_bound_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (place_bound_holds_1 fiber_difference_mem number_field_valuation_condition_valid _ _ (prime_power_window_iterate_jump_1 2 4) (growth_duality_hypotheses_of_size_bounds 2) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2)))
    (valuation_condition_of_iterate_jump 4 (by norm_num)) (number_field_specialization_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1)) (generation_number_field_valuation_condition _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))

theorem computable_iterated_faltings_bound (i : ℕ) : Computable (w_arith.V.EffectiveForm_1.jump_1^[i] vojtaConst_1) ∧
    Computable₂ (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[i] vojtaConst_1)) :=
  open Corollaries_1.GeneratedCotangent_1 in
  ⟨computable_iterated_jump effective_form_bombieri_lang_height w_arith.VojtaEffective_1.computable_vojta_constant_and_bounds.1 i,
    computable_faltings_coset_bound (computable_iterated_jump effective_form_bombieri_lang_height w_arith.VojtaEffective_1.computable_vojta_constant_and_bounds.1 i)⟩

end w_arith.NatBounds.LogCotangent_1
