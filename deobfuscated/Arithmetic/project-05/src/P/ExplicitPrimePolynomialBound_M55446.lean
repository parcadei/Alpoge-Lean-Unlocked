import P.ExplicitWeierstrassBoundHolds_M88545
import P.RationalDiagonalBound_M13954
import P.PolynomialPrimeLemma_M93970
import P.EffectiveIntermediateFieldBound_M12511
import P.OneLeNaturalRadical_M94222
import P.PrimeIndexMulPowLe_M35658
import P.DerivedIntegerRingBound_M72072

namespace w_arith.NatBounds.RealIntegerBounds

open AbcStatement_1 Corollaries_1 ArithmeticLogBounds

theorem four_term_relation_of_prime_condition : integer_polynomial_bound_condition log_height_bound := fun f hf H n h2 hH =>
  FinitePolynomialEstimates.ExplicitInequalities_1.integer_polynomial_effective_bound _ n f hf rfl H h2 hH

theorem integer_ring_bound_at_cubic_parameters {M : ℕ → ℕ → ℕ} (hM : integer_polynomial_bound_condition M) : cubic_radical_inequality (M 3 15) := by
  intro f hf h3 H h2 hH a b hab eva_108
  have h_ne_zero_173 : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor h_ne_zero_173, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab eva_108
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h_ne_zero_173) _)
    (Nat.cast_nonneg _))

theorem explicit_prime_polynomial_bound :
    prime_threshold_condition (prime_degree_cutoff_1 (ExplicitConstantsForm_1.integerConstant_1 49)
      (IntegralModel.polynomial_global_bound ExplicitConstantsForm_1.degree_step_bound)) :=
  polynomial_prime_lemma _ _ NaturalArithmetic_3.explicit_weierstrass_bound_holds (IntegralModel.polynomial_bound_at_constant_of_field_estimate ExplicitConstantsForm_1.etale_solution_of_degree_step)

theorem explicit_log_finset_bound :
    polynomial_constant_condition (prime_coefficient_cutoff (ExplicitConstantsForm_1.integerConstant_1 49)
      (IntegralModel.polynomial_stage_bound ExplicitConstantsForm_1.degree_step_bound 1 3)) :=
  prime_polynomial_property_6 _ _ NaturalArithmetic_3.explicit_weierstrass_bound_holds
    (IntegralModel.prime_polynomial_degree_bound_of_field_estimate ExplicitConstantsForm_1.etale_solution_of_degree_step 1 3 le_rfl)

theorem explicit_prime_bound :
    sieve_threshold_condition (prime_exponent_bound_1 (ExplicitConstantsForm_1.integerConstant_1 49) (log_height_bound 3 15)) :=
  prime_polynomial_test_1 _ _ NaturalArithmetic_3.explicit_weierstrass_bound_holds (integer_ring_bound_at_cubic_parameters four_term_relation_of_prime_condition)

theorem diagonal_max_bound :
    initial_cutoff_condition (max (NumberFieldPolynomials_4.diagonal_bound_1 RationalSubfield.rational_field_bound 2) 2) :=
  arithmetic_criterion_1 _ RationalSubfield.rational_diagonal_bound

theorem diagonal_max_condition :
    uniform_cutoff_condition (max (NumberFieldPolynomials_4.diagonal_bound_1 RationalSubfield.rational_field_bound 2) 2) :=
  auxiliary_criterion_1 _ RationalSubfield.rational_diagonal_bound

theorem uniform_extension_degree_bound :
    number_field_uniform_bound_1 (degree_majorant_1 ExplicitConstantsForm_1.degree_step_bound uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1.primitive_recursive_degree_bound
      (degree_majorant field_height_bound_2)) :=
  intermediate_field_criterion_holds _ _ ExplicitConstantsForm_1.etale_solution_of_degree_step uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1.effective_intermediate_field_bound_1

theorem uniform_extension_degree_estimate :
    intermediate_field_threshold_1 (degree_majorant_1 ExplicitConstantsForm_1.degree_step_bound uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1.primitive_recursive_degree_bound
      (degree_majorant field_height_bound_2)) :=
  intermediate_number_field_condition_6 _ _ ExplicitConstantsForm_1.etale_solution_of_degree_step uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1.effective_intermediate_field_bound_1

theorem prime_finset_degree_bound :
    prime_polynomial_thresholds (prime_degree_height_bound logarithmic_height_bound) fun d H => d * polynomial_prime_cutoff d H :=
  prime_polynomial_bound_2 _ explicit_polynomial_ring_bound power_nonresonance.prime_polynomial_condition_41

theorem polynomial_log_bounds :
    polynomial_range_condition (uniform_polynomial_cutoff log_height_bound) (cubic_discriminant_bound log_height_bound) :=
  number_field_polynomial_bounds_of_integer_bound four_term_relation_of_prime_condition

theorem integer_ring_log_bound : number_field_polynomial_bound_spec (indexed_field_bound log_height_bound) :=
  ring_bound_of_integer_bound four_term_relation_of_prime_condition

theorem integer_ring_log_estimate : polynomial_degree_spec_1 (indexed_degree_bound log_height_bound) :=
  derived_integer_ring_bound four_term_relation_of_prime_condition

end w_arith.NatBounds.RealIntegerBounds
