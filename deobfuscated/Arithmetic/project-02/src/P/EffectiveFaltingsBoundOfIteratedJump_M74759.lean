import P.PrimePowerWindowIterateJump_M77791
import P.AbelianFiniteSetBound_M48639
import P.RationalEvalOfProjectiveValuation_M20828
import P.IterateLeMajorant_M00824
import P.ZeroLocusOfPositiveDifferentialRank_M39556
import P.ResidueCongrMul_M69583
import P.NonzeroOfAvoidsSubgroup_M60515
import P.MajorantIterateMono_M00102
import P.AevalSmulOfIsHomogeneous_M66864
import P.CombineIterateBounds_M37256

namespace w_arith.NatBounds.LogCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1

theorem number_field_extension_condition_vojta_jump : number_field_extension_condition_22 (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) :=
  is_intermediate_number_field_holds (intermediate_number_field_predicate_holds (intermediate_number_field_condition_holds_2 derivation_vanishes_holds) galois_product_coefficient fiber_difference_mem) _ _ _ (prime_power_window_iterate_jump_1 2 3)
    (prime_power_window_iterate_jump_1 3 4) (growth_duality_hypotheses_of_size_bounds 2) (field_tower_compatible _ _ (prime_power_window_iterate_jump_1 2 3).1 (growth_duality_hypotheses_of_size_bounds 2) (number_field_valuation_condition_holds_13 _ _ (prime_power_window_iterate_jump_1 2 3) (growth_duality_hypotheses_of_size_bounds 2)))
    (valuation_extension_condition_satisfied _ _ (prime_power_window_iterate_jump_1 1 2) (growth_duality_hypotheses_of_size_bounds 1))

theorem faltings_coset_bound_of_vojta : effective_faltings_bounds (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1)) :=
  finite_subextension_condition _ number_field_extension_condition_vojta_jump

end w_arith.NatBounds.LogCotangent_1

namespace AbelianSetting_1

open w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1

theorem effective_faltings_bound_of_iterated_jump : effective_faltings_bound_1 (w_arith.V.EffectiveForm_1.jump_1^[5] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[5] vojtaConst_1)) :=
  is_compatible_holds abelian_coordinate_compatibility_holds (polynomial_derivation_rank polynomial_factorization_condition_1 has_elimination_polynomial_holds polynomial_identity_valid) _ _ (prime_power_window_iterate_jump_1 4 5)
    (number_field_extension_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 1 4) (subfield_growth _ _ (positive_index_computation 1))) number_field_extension_condition_vojta_jump

theorem effective_faltings_condition_holds : effective_faltings_condition_3 :=
  growth_filtration_condition_holds abelian_coordinate_compatibility_holds projective_equation_criterion_holds (polynomial_derivation_rank polynomial_factorization_condition_1 has_elimination_polynomial_holds polynomial_identity_valid)

end AbelianSetting_1
