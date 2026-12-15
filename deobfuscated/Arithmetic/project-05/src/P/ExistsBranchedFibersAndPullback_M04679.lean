import P.EtaleSolutionOfDegreeStep_M15099
import P.IntegerPolynomialEffectiveBound_M19720
import P.DedekindHeightEstimate_M52863
import P.ComputablePolynomialPartPow_M82604
import P.IntegralPolynomialBoundOfRingBound_M98499
import P.PrimrecPow_M78238
import P.OneLeNaturalRadical_M65421
import P.FinitePolynomialBoundOfPrimeEstimate_M07935
import P.RadicalLeFourPowLog_M72459
import P.FactorialProductIndexBound_M66548
import P.SumRangeEqRec_M89138
import P.PrimeFactorConditionHolds_M40526

namespace w_arith.NatBounds.ArithmeticLogBounds

open AbcStatement_1 Corollaries_1 Corollaries_1.power_nonresonance NumberField Module

def log_height_bound : ℕ → ℕ → ℕ := FinitePolynomialEstimates.ExplicitInequalities_1.polynomial_iteration_bound FiniteIndexFilters.ExplicitInequalities_1.computation_bound

def logarithmic_height_bound (e H n : ℕ) : ℕ := (H + 2) ^ log_height_bound e n

def linear_independence_cutoff (e H n : ℕ) : ℕ := logarithmic_height_bound e H n + 1

def logarithmic_field_bound (d D : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  combined_height_bound ramification_height_degree_bound dedekind_height_bound_3 fun n => ExplicitConstantsForm_1.degree_step_bound d n * D

theorem degree_step_discriminant_bound (F : Type) [Field F] [NumberField F] :
    log_height_radical_bound F fun n => ExplicitConstantsForm_1.degree_step_bound (finrank ℚ F) n * (discr F).natAbs := by
  intro n x hx0 hx1
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have exh_100 : 1 + Real.log |(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.log_le_sub_one_of_pos hD]
  refine (ExplicitConstantsForm_1.etale_solution_of_degree_step _ n F rfl x hx0 hx1).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem exists_branched_fibers_and_pullback : polynomial_bound_spec_2 (arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 ExplicitConstantsForm_1.degree_step_bound) :=
  dedekind_height_estimate ExplicitConstantsForm_1.etale_solution_of_degree_step

theorem sharp_height_bound :
    polynomial_bound_spec_4 (combined_arithmetic_bound_1 ramification_height_degree_bound dedekind_height_bound_3 ExplicitConstantsForm_1.sharpConstant_1) :=
  dedekind_bound_of_degree_and_height ExplicitConstantsForm_1.sharp_abc_reciprocal_bound

theorem number_field_log_discriminant_bound (F : Type) [Field F] [NumberField F] :
    separable_int_polynomial_estimate_condition F (logarithmic_field_bound (finrank ℚ F) (discr F).natAbs) :=
  field_bound_of_degree_and_height F (degree_step_discriminant_bound F)

theorem height_one_bound_of_degree_and_discriminant (F : Type) [Field F] [NumberField F] :
    number_field_bound_spec_1 F (polynomial_part_aux_bound (logarithmic_field_bound (finrank ℚ F) (discr F).natAbs) (finrank ℚ F)) :=
  height_one_bound_of_finrank F (number_field_log_discriminant_bound F)

theorem toric_dedekind_corollary : uniform_polynomial_bound_condition_2 logarithmic_height_bound :=
  fun f hf H n hH a b hab eva_108 => by
    rw [logarithmic_height_bound, Nat.cast_pow]
    exact FinitePolynomialEstimates.ExplicitInequalities_1.integer_polynomial_effective_bound _ n f hf rfl (H + 2) (Nat.le_add_left 2 H)
      (fun i => (hH i).trans (Int.ofNat_le.2 (Nat.le_add_right H 2))) a b hab eva_108

theorem explicit_integral_ring_bound : joint_polynomial_bound_condition linear_independence_cutoff :=
  successor_bound_of_integer_estimate toric_dedekind_corollary

theorem log_height_bound_spec : ternary_polynomial_bound_spec logarithmic_height_bound :=
  integer_bound_of_uniform_estimate toric_dedekind_corollary

theorem log_parameter_integrality :
    dedekind_bound_spec (extension_height_bound_4 logarithmic_height_bound) :=
  integral_bound_of_dedekind_transform log_height_bound_spec

theorem explicit_prime_polynomial_estimate : uniform_prime_bound (prime_polynomial_cutoff logarithmic_height_bound) :=
  prime_polynomial_estimate_of_integral_bound log_height_bound_spec

theorem polynomial_support_log_bound :
    polynomial_support_bound_condition (uniform_support_bound logarithmic_height_bound) :=
  finsupp_polynomial_bound_of_integral_bound toric_dedekind_corollary

theorem integral_polynomial_bound_spec_of_log_height : integral_polynomial_bound_spec (integral_degree_bound_2 logarithmic_height_bound) :=
  integral_polynomial_bound_of_ring_bound toric_dedekind_corollary

theorem polynomial_finset_explicit_bound :
    finite_polynomial_threshold (polynomial_search_bound ExplicitConstantsForm_1.integerConstant_1 (prime_polynomial_cutoff logarithmic_height_bound)) :=
  finite_polynomial_bound_of_prime_estimate ExplicitConstantsForm_1.natural_inequality_at_reciprocal explicit_prime_polynomial_estimate

theorem lt_bound_of_factorial_product_eq {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (height_bound_prod : (l.map Nat.factorial).prod = n.factorial) :
    n < prime_set_index_bound (logarithmic_height_bound 2 2 1) (logarithmic_height_bound 100 (Nat.factorial 100) 1) :=
  factorial_product_index_bound log_height_bound_spec hl height_bound_prod

theorem arithmetic_tuple_bounds {n d k y l : ℕ} (h : admissible_counting_parameters n d k y l) (exists_compatible_local_transform : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ polynomial_bound_constant linear_independence_cutoff ∧ d ≤ polynomial_bound_constant linear_independence_cutoff ∧ k ≤ polynomial_bound_constant linear_independence_cutoff ∧
      y ≤ polynomial_bound_constant linear_independence_cutoff ∧ l ≤ polynomial_bound_constant linear_independence_cutoff :=
  exponential_equation_parameter_bounds explicit_integral_ring_bound h exists_compatible_local_transform

theorem explicit_polynomial_ring_bound :
    uniform_degree_threshold (polynomial_count_bound logarithmic_height_bound) :=
  prime_factor_condition_holds _ log_height_bound_spec

theorem prime_integer_log_bound :
    prime_polynomial_uniform_cutoff (polynomial_family_size_bound_1 logarithmic_height_bound) :=
  prime_polynomial_condition_39 _ log_height_bound_spec

theorem polynomial_prime_log_bound :
    prime_polynomial_degree_cutoff (polynomial_pair_bound_1 logarithmic_height_bound) :=
  prime_polynomial_condition_holds _ log_height_bound_spec

theorem polynomial_prime_log_bound_at_one :
    prime_polynomial_threshold fun a => polynomial_pair_bound_1 logarithmic_height_bound a 1 :=
  prime_polynomial_criterion_1 _ log_height_bound_spec

end w_arith.NatBounds.ArithmeticLogBounds
