module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem exists_natural_inequality_constant (h_loc_13884 : prime_sieve_condition) (habc : SmoothHypersurfaceEstimates) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ NaturalInequalityAt_1 ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right K 1, h_loc_13884 ε K (max K 1) (le_max_left K 1) hK⟩

theorem exists_uniform_integer_bound (h_loc_12389 : prime_polynomial_condition_2) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality)
    (habc : SmoothHypersurfaceEstimates) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, prime_growth_condition_1 ε K :=
  (habc ε hε).imp fun K hK => h_arg_10825 h_loc_12389 ε K hε hK

theorem exists_constant_of_estimates (h_loc_12389 : prime_polynomial_condition_2) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality)
    (h_arg_5607 : polynomial_abc_of_prime_growth) (habc : SmoothHypersurfaceEstimates) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, polynomial_abc_condition ε K :=
  (exists_uniform_integer_bound h_loc_12389 h_arg_10825 habc ε hε).imp fun K hK => h_arg_5607 h_loc_12389 ε K hε hK

theorem exists_integer_inequality_constant (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_653 : prime_asymptotic_condition) (habc : SmoothHypersurfaceEstimates) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, polynomial_estimate_condition ε K :=
  (exists_uniform_integer_bound h_loc_12389 h_arg_10825 habc ε hε).imp fun K hK => h_loc_653 h_loc_12389 h_le_4834 ε K hε hK

theorem prime_polynomial_auxiliary_condition (h_loc_12389 : prime_polynomial_condition_2) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality)
    (h_arg_5607 : polynomial_abc_of_prime_growth) (h_loc_3049 : polynomial_prime_count_condition) : polynomial_prime_law := fun habc =>
  h_loc_3049 (exists_constant_of_estimates h_loc_12389 h_arg_10825 h_arg_5607 habc)

theorem prime_polynomial_auxiliary_bound (h_loc_12389 : prime_polynomial_condition_2) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality)
    (h_arg_5607 : polynomial_abc_of_prime_growth) (h_arg_6686 : prime_polynomial_radical_condition) : polynomial_prime_predicate := fun habc =>
  h_arg_6686 (exists_constant_of_estimates h_loc_12389 h_arg_10825 h_arg_5607 habc (1 / 11) (by norm_num))

theorem prime_polynomial_auxiliary_estimate (h_loc_12389 : prime_polynomial_condition_2)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_arg_5607 : polynomial_abc_of_prime_growth)
    (h_arg_4458 : prime_congruence_bound_1) : polynomial_prime_specification := fun habc =>
  h_arg_4458 (exists_constant_of_estimates h_loc_12389 h_arg_10825 h_arg_5607 habc)

theorem polynomial_prime_bound_of_estimates (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_le_527 : prime_density_bound) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_653 : prime_asymptotic_condition)
    (h_arg_2524 : uniform_prime_density_condition) : prime_polynomial_conjecture := fun habc =>
  h_arg_2524 h_le_527
    (exists_integer_inequality_constant h_loc_12389 h_le_4834 h_arg_10825 h_loc_653 habc (1 / 83) (by norm_num))

theorem polynomial_prime_hypothesis_of_conditions (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_le_527 : prime_density_bound) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_653 : prime_asymptotic_condition)
    (h_arg_2524 : uniform_prime_density_condition) (h_arg_14605 : prime_modulus_condition_5) :
    polynomial_prime_hypothesis_5 := fun habc =>
  h_arg_14605 (polynomial_prime_bound_of_estimates h_loc_12389 h_le_4834 h_le_527 h_arg_10825 h_loc_653 h_arg_2524 habc)

theorem prime_polynomial_combined_condition (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_653 : prime_asymptotic_condition)
    (h_arg_6999 : pri_106) : prime_polynomial_statement := fun habc =>
  h_arg_6999 (exists_integer_inequality_constant h_loc_12389 h_le_4834 h_arg_10825 h_loc_653 habc (1 / 6) (by norm_num))

theorem prime_polynomial_combined_estimate (h_loc_12389 : prime_polynomial_condition_2) (h_loc_17475 : prime_divisor_condition)
    (h_arg_3571 : prime_count_estimate) : prime_polynomial_constraint := fun habc =>
  h_arg_3571 ((habc (1 / 2) (by norm_num)).imp fun K hK => h_loc_17475 h_loc_12389 K hK)

theorem polynomial_condition_of_prime_hypotheses (h_loc_12389 : prime_polynomial_condition_2) (h_arg_780 : radical_le_four_pow_condition)
    (h_arg_5066 : prime_polynomial_estimate_condition_1) (h_arg_8984 : prime_polynomial_estimate_condition)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : prime_count_uniformity)
    (h_arg_3588 : prime_square_condition) : prime_polynomial_requirement := fun habc =>
  h_arg_3588 h_arg_5066 h_arg_8984 fun ε hε =>
    (exists_uniform_integer_bound h_loc_12389 h_arg_10825 habc ε hε).imp fun K hK =>
      h_loc_17475 h_loc_12389 h_arg_780 ε K hε hK

theorem polynomial_estimate_of_prime_hypotheses (h_loc_12389 : prime_polynomial_condition_2) (h_arg_780 : radical_le_four_pow_condition)
    (h_loc_17475 : prime_power_condition_3) (h_arg_14388 : prime_multiplicity_condition) : prime_polynomial_postulate :=
  fun habc => h_arg_14388 ⟨1, (habc 1 one_pos).imp fun K hK => h_loc_17475 h_loc_12389 h_arg_780 1 K one_pos hK⟩

theorem prime_polynomial_intermediate_bound (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_loc_13884 : prime_sieve_condition) (h_arg_84 : prime_error_bound_2) (h_loc_17475 : prime_polynomial_sieve_condition)
    (h_loc_10044 : prime_sieve_bound) (h_arg_7199 : polynomial_value_condition_3) : prime_polynomial_principle :=
  fun habc => h_arg_7199 h_arg_84 <| h_loc_10044 fun ε hε =>
    (exists_natural_inequality_constant h_loc_13884 habc ε hε).imp fun K hK => h_loc_17475 h_loc_12389 h_le_4834 ε K hε hK.1 hK.2

theorem prime_polynomial_intermediate_estimate (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_loc_17475 : prime_factor_bound_1) (h_arg_12473 : polynomial_factor_bound_1) : prime_polynomial_assertion :=
  fun habc => h_arg_12473 ((habc (1 / 6) (by norm_num)).imp fun K hK => h_loc_17475 h_loc_12389 h_le_4834 K hK)

theorem combine_prime_polynomial_estimates (h_loc_12389 : prime_polynomial_condition_2) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality)
    (h_loc_17475 : prime_sieve_condition_1) (h_arg_8454 : polynomial_prime_count_condition_2) : prime_polynomial_relation :=
  fun habc => h_arg_8454 fun ε hε =>
    (exists_uniform_integer_bound h_loc_12389 h_arg_10825 habc ε hε).imp fun K hK => h_loc_17475 h_loc_12389 ε K hε hK

theorem polynomial_prime_bound_of_conditions (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : prime_sieve_condition_1)
    (h_arg_8454 : polynomial_prime_count_condition_2) (h_arg_12473 : polynomial_prime_support) :
    polynomial_prime_bound_1 := fun habc =>
  h_arg_12473 h_le_4834 (combine_prime_polynomial_estimates h_loc_12389 h_arg_10825 h_loc_17475 h_arg_8454 habc)

theorem polynomial_prime_estimate_of_conditions (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_arg_780 : radical_le_four_pow_condition) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality)
    (h_loc_17475 : prime_support_condition_4) (h_arg_12473 : polynomial_prime_density) :
    polynomial_prime_estimate := fun habc =>
  h_arg_12473 h_le_4834 <| (exists_uniform_integer_bound h_loc_12389 h_arg_10825 habc (1 / 4) (by norm_num)).imp
    fun K hK => h_loc_17475 h_loc_12389 h_arg_780 (1 / 4) K (by norm_num) hK

theorem combine_prime_polynomial_bounds (h_loc_12389 : prime_polynomial_condition_2) (h_arg_14454 : uniform_prime_estimate_1)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : polynomial_density_condition)
    (h_arg_7121 : prime_condition_of_uniform_inequality) : prime_polynomial_test := fun habc =>
  h_arg_7121 fun ε hε =>
    (exists_uniform_integer_bound h_loc_12389 h_arg_10825 habc ε hε).imp fun K hK => h_loc_17475 h_loc_12389 h_arg_14454 ε K hε hK

theorem polynomial_prime_relation_of_conditions (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_arg_14454 : uniform_prime_estimate_1) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : polynomial_density_condition)
    (h_arg_7121 : prime_condition_of_uniform_inequality) (h_arg_12473 : prime_polynomial_count_condition_1) :
    polynomial_prime_relation_1 := fun habc =>
  h_arg_12473 h_le_4834 (combine_prime_polynomial_bounds h_loc_12389 h_arg_14454 h_arg_10825 h_loc_17475 h_arg_7121 habc)

theorem polynomial_prime_property_of_conditions (h_loc_12389 : prime_polynomial_condition_2) (h_le_4834 : prime_polynomial_condition_1)
    (h_arg_14454 : uniform_prime_estimate_1) (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : polynomial_density_condition)
    (h_arg_7121 : prime_condition_of_uniform_inequality) (h_arg_84 : polynomial_prime_multiplicity) :
    polynomial_prime_property_1 := fun habc =>
  h_arg_84 h_le_4834 (combine_prime_polynomial_bounds h_loc_12389 h_arg_14454 h_arg_10825 h_loc_17475 h_arg_7121 habc)

theorem prime_polynomial_of_finset_condition (h_loc_12389 : prime_polynomial_condition_2) (h_loc_17475 : prime_density_bound_1)
    (h_arg_4559 : polynomial_radical_bound) : prime_polynomial_law := fun habc =>
  h_arg_4559 ((habc (1 / 17) (by norm_num)).imp fun K hK => h_loc_17475 h_loc_12389 K hK)

theorem prime_polynomial_combined_estimate_1 (h_loc_12389 : prime_polynomial_condition_2) (h_loc_13884 : prime_sieve_condition)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : prime_value_inequality_of_growth)
    (h_arg_1235 : prime_polynomial_growth_condition_1) : prime_polynomial_predicate := fun habc => by
  obtain ⟨K, hK1, hK⟩ := exists_natural_inequality_constant h_loc_13884 habc (1 / 4) (by norm_num)
  exact h_arg_1235 ⟨K, by linarith,
    h_loc_17475 h_loc_12389 (1 / 4) K (by norm_num) hK1 (h_arg_10825 h_loc_12389 (1 / 4) K (by norm_num) hK)⟩

theorem polynomial_prime_conclusion_of_conditions (h_loc_12389 : prime_polynomial_condition_2) (h_loc_13884 : prime_sieve_condition)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : prime_value_inequality_of_growth)
    (h_arg_1235 : prime_polynomial_growth_condition_1) (h_arg_335 : polynomial_sieve_estimate) :
    polynomial_prime_conclusion_1 := fun habc =>
  h_arg_335 (prime_polynomial_combined_estimate_1 h_loc_12389 h_loc_13884 h_arg_10825 h_loc_17475 h_arg_1235 habc)

theorem prime_polynomial_of_real_estimate (h_loc_12389 : prime_polynomial_condition_2) (h_loc_17475 : prime_count_estimate_1)
    (h_arg_2019 : uniform_prime_estimate_2) : prime_polynomial_specification := fun habc =>
  h_arg_2019 fun ε hε => (habc ε hε).imp fun K hK => h_loc_17475 h_loc_12389 ε K hε hK

theorem polynomial_condition_of_prime_estimate (h_arg_780 : radical_le_four_pow_condition)
    (h_loc_17475 : prime_interval_condition) (h_loc_15878 : effective_prime_bound) : polynomial_prime_estimate_7 :=
  fun habc => h_loc_15878 <| (habc 1 one_pos).elim fun K hK =>
    ⟨1, K, one_pos, h_loc_17475 h_arg_780 1 K one_pos hK⟩

theorem prime_polynomial_of_finset_estimate (h_loc_12389 : prime_polynomial_condition_2) (h_arg_8941 : polynomial_prime_density_condition_1)
    (h_arg_10825 : prime_growth_of_positive_epsilon_inequality) (h_loc_17475 : prime_sieve_condition_1)
    (h_arg_8454 : polynomial_prime_count_condition_2) (h_arg_7325 : prime_polynomial_count_condition) : polynomial_prime_bound_6 :=
  fun habc =>
    h_arg_7325 h_arg_8941 (combine_prime_polynomial_estimates h_loc_12389 h_arg_10825 h_loc_17475 h_arg_8454 habc)

theorem polynomial_prime_bound_of_radical (h_arg_12369 : polynomial_prime_density_condition_2) (h_arg_330 : prime_residue_condition_27) :
    smooth_hypersurface_iff_radical_bound :=
  h_arg_330 h_arg_12369

end Corollaries_1
