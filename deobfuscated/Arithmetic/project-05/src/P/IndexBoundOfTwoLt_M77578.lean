import P.EffectiveFaltingsBoundOfIteratedJump_M74759
import P.UltrafilterBoxesOfDoubleJump_M36341
import P.AbelianArithmeticBound_M66122
import P.ExistsHomogeneousExtension_M25053
import P.NumberFieldPolynomialBound_M63607
import P.SubfieldDegreeBound_M54769
import P.AlgOfSizeMono_M00806
import P.AevalSmulOfIsHomogeneous_M69690
import P.NumberFieldExtensionCondition_M99171
import P.CombineIterateBounds_M76610
import P.NumberFieldExtensionCondition_M19593
import P.ExistsSubstitutionDifference_M31923

namespace AbelianSetting_1

open w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1

theorem index_bound_of_two_lt (j : ℕ) (h : 2 < j := by norm_num) : normalized_addition_law_lift (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) :=
  subextension_bound_lift_holds polynomial_arithmetic_criterion (subfield_degree_bound number_field_valuation_condition_2 polynomial_arithmetic_criterion) _ _ (prime_power_window_iterate_jump_1 2 j h) (growth_duality_hypotheses_of_size_bounds 2)
    (number_field_extension_hypothesis_holds _ _ (prime_power_window_iterate_jump_1 1 2) (subfield_growth _ _ (positive_index_computation 1))) (number_field_height_criterion _ _ (prime_power_window_iterate_jump_1 1 2) (growth_duality_hypotheses_of_size_bounds 1))

theorem effective_intermediate_field_bound : extension_growth_condition_1 (w_arith.V.EffectiveForm_1.jump_1^[8] vojtaConst_1) :=
  number_field_extension_condition_85 abelian_coordinate_compatibility_holds (polynomial_derivation_rank polynomial_factorization_condition_1 has_elimination_polynomial_holds polynomial_identity_valid) geometric_polynomial_criterion _ _ (prime_power_window_iterate_jump_1 7 8)
    (index_bound_of_two_lt 7) faltings_coset_bound_of_jump

theorem effective_polynomial_height_bound : field_degree_growth_condition_1 (w_arith.V.EffectiveForm_1.jump_1^[8] vojtaConst_1) :=
  basic_number_field_condition abelian_coordinate_compatibility_holds (polynomial_derivation_rank polynomial_factorization_condition_1 has_elimination_polynomial_holds polynomial_identity_valid) geometric_polynomial_criterion coset_count_condition_holds
    uniform_polynomial_bounds_hold _ _ (prime_power_window_iterate_jump_1 7 8) (index_bound_of_two_lt 7) effective_faltings_coset_estimate_2.1

theorem effective_polynomial_degree_bound : generator_growth_condition (w_arith.V.EffectiveForm_1.jump_1^[8] vojtaConst_1) :=
  number_field_extension_condition_146 abelian_coordinate_compatibility_holds projective_equation_criterion_holds (polynomial_derivation_rank polynomial_factorization_condition_1 has_elimination_polynomial_holds polynomial_identity_valid) geometric_polynomial_criterion
    coset_count_condition_holds uniform_polynomial_bounds_hold _ _ (prime_power_window_iterate_jump_1 7 8) (index_bound_of_two_lt 7) effective_faltings_coset_estimate_2.2

theorem multivariate_number_field_bound : intermediate_field_size_hypothesis := admissibility_1 effective_faltings_condition_holds

end AbelianSetting_1

theorem w_arith.NatBounds.LogCotangent_1.effective_polynomial_estimate_2 :
    Corollaries_1.LogCotangent_1.polynomial_degree_growth_bound (w_arith.V.EffectiveForm_1.jump_1^[7] w_arith.VojtaEffective_1.vojtaConst_1) :=
  Corollaries_1.LogCotangent_1.number_field_polynomial_bound_97 _ _ (prime_power_window_iterate_jump_1 6 7) vojta_iterate_coset_bound
