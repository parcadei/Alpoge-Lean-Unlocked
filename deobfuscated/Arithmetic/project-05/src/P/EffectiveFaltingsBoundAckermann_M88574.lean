import P.EffectiveFaltingsBoundOfIteratedJump_M74759
import P.ExistsComplementaryRankMinor_M86270

namespace AbelianSetting_1

open w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1

theorem effective_faltings_bound_ackermann : effective_faltings_bound_1 (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5) :=
  is_compatible_holds abelian_coordinate_compatibility_holds (polynomial_derivation_rank polynomial_factorization_condition_1 has_elimination_polynomial_holds polynomial_identity_valid) _ _ (w_arith.EffectiveRankBounds.theta_locus_ackermann 4 17)
    (number_field_extension_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 1 4) (subfield_growth _ _ (positive_index_computation 1))) number_field_extension_condition_vojta_jump

end AbelianSetting_1

namespace w_arith.NatBounds.LogCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1

theorem ackermann_growth_certificate : extension_degree_and_log_height_bounds (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5) :=
  local_valuation_estimate_2 _ _ _ (prime_power_window_iterate_jump_1 4 5) (w_arith.EffectiveRankBounds.theta_locus_ackermann 5 18) (growth_duality_hypotheses_of_size_bounds 4) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 4 5) (growth_duality_hypotheses_of_size_bounds 4))
    (number_field_valuation_test_holds number_field_valuation_condition_2 _ _ (prime_power_window_iterate_jump_1 1 4).1 (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1)))
    (number_field_valuation_bound_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (place_bound_holds_1 fiber_difference_mem number_field_valuation_condition_valid _ _ (prime_power_window_iterate_jump_1 2 4) (growth_duality_hypotheses_of_size_bounds 2) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2)))
    (valuation_condition_of_iterate_jump 4 (by norm_num)) (number_field_specialization_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1)) (generation_number_field_valuation_condition _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))

end w_arith.NatBounds.LogCotangent_1
