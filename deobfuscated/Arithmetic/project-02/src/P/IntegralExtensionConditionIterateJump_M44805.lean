import P.PrimePowerWindowIterateJump_M77791
import P.AbelianArithmeticBound_M66122
import P.BoundedLinearForm_M49300
import P.ExistsUpperTriangularFactor_M93324
import P.TotalDegreeAevalLe_M08487
import P.AlgebraicSizeUnderEmbedding_M96945
import P.ExistsPrimitivePolynomialPresentation_M80204
import P.ExistsBoundedIntegralMultiplier_M96656
import P.FinitePlaceEstimate_M66055
import P.AlgOfSizeNormalizedEval_M71436
import P.HasNormalizedValuationHolds_M93283
import P.PolynomialBoundOfExtension_M10595
import P.IntegerPolynomialValuationNsmul_M88374
import P.MapRationalMulVec_M52191
import P.NonarchimedeanEstimate_M72705
import P.NumberFieldValuationConclusionHolds_M82102
import P.ValuationGrowthEstimate_M58165
import P.AevalAlgHom_M00938
import P.NumberFieldValuationBound_M18161

namespace w_arith.NatBounds.LogCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1

theorem integral_extension_condition_iterate_jump (j : ℕ) (h : 0 < j) : Pol_100.siegel_family_integral_extension_condition (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  have exists_bihomogeneous_coordinates := w_arith.NatBounds.GeneratedCotangent_1.stable_lift_family vojtaConst_1 fun _ => le_rfl
  Pol_100.integral_size_bound_1 _ _ (positive_index_computation j h) exists_bihomogeneous_coordinates.1 exists_bihomogeneous_coordinates.2.2.2.1

theorem galois_valuation_after_three_vojta_jumps : galois_valuation_condition_1 (w_arith.V.EffectiveForm_1.jump_1^[3] vojtaConst_1) :=
  finite_place_estimate_8 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) (integral_extension_condition_iterate_jump 2 (by norm_num)) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2))

theorem effective_vojta_bound_of_iterated_jump : polynomial_action_difference_mem_subgroup (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1) :=
  number_field_valuation_estimate_13 local_valuation_condition_holds_8 witt_lift_subtraction valuation_product_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 6 7) (growth_duality_hypotheses_of_size_bounds 6)
    (local_valuation_condition_43 finite_place_condition_holds_2 geometric_torsion_finite number_field_valuation_condition_2 local_valuation_condition_holds_8 _ _ (prime_power_window_iterate_jump_1 1 6)
      (has_finite_place_holds finite_place_condition_holds_2 _ _ (positive_index_computation 1)))
    (local_integrality_1 _ _ _ (prime_power_window_iterate_jump_1 4 5) (prime_power_window_iterate_jump_1 5 6) (growth_duality_hypotheses_of_size_bounds 4) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 4 5) (growth_duality_hypotheses_of_size_bounds 4))
      (number_field_valuation_conclusion_holds _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1)) (number_field_valuation_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 3 4) (growth_duality_hypotheses_of_size_bounds 3) galois_valuation_after_three_vojta_jumps))
    (finite_place_criterion _ _ (prime_power_window_iterate_jump_1 1 6) (growth_duality_hypotheses_of_size_bounds 1)) (place_compatibility_law _ _ (prime_power_window_iterate_jump_1 1 6)) (number_field_valuation_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 3 6) (growth_duality_hypotheses_of_size_bounds 3) galois_valuation_after_three_vojta_jumps)
    (polynomial_bound_of_extension _ _ (prime_power_window_iterate_jump_1 3 6) (growth_duality_hypotheses_of_size_bounds 3) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 3))
      (normalized_valuation_condition_holds_1 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2))) galois_valuation_after_three_vojta_jumps)

theorem local_place_condition_vojta_jump : nonarchimedean_place_condition (w_arith.V.EffectiveForm_1.jump_1^[7] vojtaConst_1) :=
  nonarchimedean_estimate_1 number_field_valuation_condition_valid local_valuation_condition_holds_7 _ _ _ (prime_power_window_iterate_jump_1 4 5) (prime_power_window_iterate_jump_1 5 7) (growth_duality_hypotheses_of_size_bounds 4)
    (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 4 5) (growth_duality_hypotheses_of_size_bounds 4)) (exists_absolute_value _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1) (integral_extension_condition_iterate_jump 1 (by norm_num)))
    (number_field_valuation_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 3 4) (growth_duality_hypotheses_of_size_bounds 3) galois_valuation_after_three_vojta_jumps) (number_field_valuation_conclusion_holds _ _ (prime_power_window_iterate_jump_1 1 4) (growth_duality_hypotheses_of_size_bounds 1))
    (unramified_place_law _ _ (prime_power_window_iterate_jump_1 1 4))

theorem multivariate_jump_bound : field_extension_growth_condition_1 (w_arith.V.EffectiveForm_1.jump_1^[10] vojtaConst_1) :=
  number_field_valuation_bound_39 _ _ _ (prime_power_window_iterate_jump_1 8 9) (prime_power_window_iterate_jump_1 9 10) (growth_duality_hypotheses_of_size_bounds 8) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 8 9) (growth_duality_hypotheses_of_size_bounds 8))
    (number_field_valuation_test_holds number_field_valuation_condition_2 _ _ (prime_power_window_iterate_jump_1 1 8).1 (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 1 8) (growth_duality_hypotheses_of_size_bounds 1)))
    (number_field_valuation_conclusion_holds _ _ (prime_power_window_iterate_jump_1 1 8) (growth_duality_hypotheses_of_size_bounds 1))
    (has_normalized_valuation_holds number_field_valuation_condition_2 _ _ (prime_power_window_iterate_jump_1 3 8) (growth_duality_hypotheses_of_size_bounds 3)
      (number_field_valuation_bound_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) _ _ (prime_power_window_iterate_jump_1 1 3) (growth_duality_hypotheses_of_size_bounds 1))
      (place_bound_holds_1 fiber_difference_mem number_field_valuation_condition_valid _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2) (local_field_condition_holds _ _ (prime_power_window_iterate_jump_1 1 2))) galois_valuation_after_three_vojta_jumps)
    (finite_place_criterion_4 _ _ (prime_power_window_iterate_jump_1 7 8) effective_vojta_bound_of_iterated_jump local_place_condition_vojta_jump)
    (number_field_valuation_bound_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) _ _ (prime_power_window_iterate_jump_1 1 8) (growth_duality_hypotheses_of_size_bounds 1)) (valuation_condition_of_iterate_jump 8 (by norm_num))
    (generation_number_field_valuation_condition _ _ (prime_power_window_iterate_jump_1 1 8) (growth_duality_hypotheses_of_size_bounds 1)) (valuation_growth_estimate _ _ (prime_power_window_iterate_jump_1 1 8))

end w_arith.NatBounds.LogCotangent_1
