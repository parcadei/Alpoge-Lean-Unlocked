import P.PresentationParameterCondition_M53470
import P.EffectivePolynomialJumpBound_M71193
import P.IterateAckLeSucc_M12325

namespace w_arith.EffectiveRankBounds

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1

theorem exists_complementary_rank_minor (j b : ℕ) : w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1 b ≤ ack (12 + j) (b + 5) := by
  have wed_100 : vojtaConst_1 = w_arith.V.EffectiveForm_1.jump_1^[7] (baseBound_1 E.constantZero_1 blockSize_1) := rfl
  rw [wed_100, ← Function.iterate_add_apply]
  refine (iterate_jump_le_ack base_bound_le_ack_iterate _ b).trans ((iterate_ack_le_succ _ 5 b).trans ?_)
  rw [Nat.add_comm 5 b]
  exact ack_mono_left _ (by omega)

theorem theta_locus_ackermann (i j : ℕ) (h : i + 13 ≤ j := by norm_num) :
    theta_locus_at 1 (w_arith.V.EffectiveForm_1.jump_1^[i] vojtaConst_1) fun b => ack j (b + 5) :=
  ⟨(prime_power_window_iterate_jump_1 i (i + 1) i.lt_succ_self).1, fun b => ((prime_power_window_iterate_jump_1 i (i + 1) i.lt_succ_self).2 b).trans
    ((exists_complementary_rank_minor (i + 1) b).trans (ack_mono_left _ (by omega)))⟩

structure ModelLiftingPrinciples : Prop where
  frobenius : number_field_valuation_condition_9
  torsion : finite_place_bound_condition_1
  good : valuation_extension_condition_7
  place : local_height_condition_2
  retraction : valuation_comparison_condition_11
  conjugate : place_normalization_condition_1
  germ_dvd_of_principal_ideal : global_valuation_condition_3
  arithmetic_polynomial_condition_18 : number_field_place_condition_8

variable (s : ModelLiftingPrinciples)
include s

theorem nat_bound_of_five_lt (j : ℕ) (h : 5 < j := by norm_num) : finite_place_condition_7 (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  s.torsion _ _ _ (prime_power_window_iterate_jump_1 4 5) (prime_power_window_iterate_jump_1 5 j h) (growth_duality_hypotheses_of_size_bounds 4) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 4 5) (growth_duality_hypotheses_of_size_bounds 4))
    (number_field_valuation_conclusion_holds _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1)) (number_field_valuation_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 3 4) (growth_duality_hypotheses_of_size_bounds 3) galois_valuation_after_three_vojta_jumps)

theorem nat_bound_of_six_lt (j : ℕ) (h : 6 < j := by norm_num) : local_order_condition (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  s.good _ _ (prime_power_window_iterate_jump_1 6 j h) (growth_duality_hypotheses_of_size_bounds 6) (nat_bound_of_five_lt s 6)

theorem effective_vojta_iterated_bound : number_field_valuation_bound_4 (w_arith.V.EffectiveForm_1.jump_1^[8] vojtaConst_1) :=
  s.conjugate local_valuation_condition_holds_8 witt_lift_subtraction valuation_product_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 7 8) (growth_duality_hypotheses_of_size_bounds 7)
    (s.frobenius finite_place_condition_holds_2 geometric_torsion_finite number_field_valuation_condition_2 local_valuation_condition_holds_8 _ _ (prime_power_window_iterate_jump_1 1 7)
      (has_finite_place_holds finite_place_condition_holds_2 _ _ (positive_index_computation 1)))
    (nat_bound_of_five_lt s 7) (nat_bound_of_six_lt s 7) (s.place _ _ (prime_power_window_iterate_jump_1 2 7) (place_compatibility_law _ _ (prime_power_window_iterate_jump_1 1 2)))
    (number_field_valuation_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 3 7) (growth_duality_hypotheses_of_size_bounds 3) galois_valuation_after_three_vojta_jumps)
    (s.retraction _ _ (prime_power_window_iterate_jump_1 3 7) (growth_duality_hypotheses_of_size_bounds 3) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 3))
      (normalized_valuation_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2))) galois_valuation_after_three_vojta_jumps)

omit s in
theorem local_place_condition_vojta_jump : nonarchimedean_place_condition (w_arith.V.EffectiveForm_1.jump_1^[8] vojtaConst_1) :=
  nonarchimedean_estimate_1 number_field_valuation_condition_valid local_valuation_condition_holds_7 _ _ _ (prime_power_window_iterate_jump_1 4 5) (prime_power_window_iterate_jump_1 5 8) (growth_duality_hypotheses_of_size_bounds 4)
    (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 4 5) (growth_duality_hypotheses_of_size_bounds 4)) (exists_absolute_value _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1) (integral_extension_condition_iterate_jump 1 (by norm_num)))
    (number_field_valuation_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 3 4) (growth_duality_hypotheses_of_size_bounds 3) galois_valuation_after_three_vojta_jumps) (number_field_valuation_conclusion_holds _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (unramified_place_law _ _ (prime_power_window_iterate_jump_1 1 4))

theorem valuation_growth_condition_of_theta_locus {A : ℕ → ℕ} (h : theta_locus_at 1 (w_arith.V.EffectiveForm_1.jump_1^[10] vojtaConst_1) A) : valuation_growth_condition A :=
  s.arithmetic_polynomial_condition_18 local_valuation_condition_holds_8 _ _ _ (prime_power_window_iterate_jump_1 9 10) h (growth_duality_hypotheses_of_size_bounds 9) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 9 10) (growth_duality_hypotheses_of_size_bounds 9))
    (number_field_valuation_test_holds number_field_valuation_condition_2 _ _ (prime_power_window_iterate_jump_1 1 9).1 (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 1 9) (growth_duality_hypotheses_of_size_bounds 1)))
    (number_field_valuation_conclusion_holds _ _ (prime_power_window_iterate_jump_1 1 9) (growth_duality_hypotheses_of_size_bounds 1))
    (has_normalized_valuation_holds number_field_valuation_condition_2 _ _ (prime_power_window_iterate_jump_1 3 9) (growth_duality_hypotheses_of_size_bounds 3)
      (number_field_valuation_bound_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) _ _ (prime_power_window_iterate_jump_1 1 3) (growth_duality_hypotheses_of_size_bounds 1))
      (place_bound_holds_1 fiber_difference_mem number_field_valuation_condition_valid _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2))) galois_valuation_after_three_vojta_jumps)
    (s.germ_dvd_of_principal_ideal _ _ (prime_power_window_iterate_jump_1 8 9) (effective_vojta_iterated_bound s) local_place_condition_vojta_jump)
    (number_field_valuation_bound_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) _ _ (prime_power_window_iterate_jump_1 1 9) (growth_duality_hypotheses_of_size_bounds 1)) (valuation_condition_of_iterate_jump 9 (by norm_num))
    (number_field_specialization_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 1 9) (growth_duality_hypotheses_of_size_bounds 1)) (nat_bound_of_six_lt s 9) (generation_number_field_valuation_condition _ _ (prime_power_window_iterate_jump_1 1 9) (growth_duality_hypotheses_of_size_bounds 1))
    (valuation_growth_estimate _ _ (prime_power_window_iterate_jump_1 1 9))

end w_arith.EffectiveRankBounds
