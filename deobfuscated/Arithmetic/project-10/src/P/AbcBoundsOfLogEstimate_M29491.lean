import P.UniformDifferentialCardinalityBound_M97818
import P.PolynomialAndValuationBounds_M85002
import P.ArithmeticEstimateCondition_M72671

namespace w_arith.triple_place_condition
open E MultivariatePolynomialCoefficients

theorem etale_solution_of_prime_residue_bound (hL : PrimePowerResidues.logarithmic_bound_condition_2) (d t : ℕ) :
    AbcStatement_1.EtaleSolution d (1 / (t + 1)) (finite_family_bound_of_bounds prime_residue_bound_of_binary_bound d t) :=
  etale_solution_of_growth bounded_period_expansion_bound hL analytic_dependence_of_operator_bounds d t

theorem natural_abc_of_log_bound (hL : PrimePowerResidues.logarithmic_bound_condition_2) (n : ℕ) :
    AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (10 ^ 6 * (n + 2)) : ℕ) :=
  natural_abc_tower_bound bounded_period_expansion_bound hL analytic_dependence_of_operator_bounds n

theorem abc_bounds_of_log_estimate (hL : PrimePowerResidues.logarithmic_bound_condition_2) : AbcStatement_1.arithmetic_estimate_condition ∧ AbcStatement_1.uniform_arithmetic_condition_1 :=
  ⟨natural_abc_of_log_bound hL, fun d t F _ _ hF x h0 h1 => (etale_solution_of_prime_residue_bound hL d t F hF x h0 h1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((triple_place_family_bound_lt_tower d t).le.trans
      (E.finite_set_log_bound.tower_monotone 2 (Nat.sub_le _ 1)))) (zero_le_one.trans (translated_modular_norm.one_le_number_field_log_bound_1 F))))⟩

end w_arith.triple_place_condition
