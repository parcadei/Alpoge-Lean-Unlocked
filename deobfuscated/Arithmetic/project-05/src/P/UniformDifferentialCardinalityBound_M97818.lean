import P.EmbeddingSubfield_M26873
import P.FiniteLogEstimateHolds_M40335
import P.ExistsPeriodEndomorphism_M51728
import P.FilteredModelLiftAbsorb_M71358
import P.LogarithmicBoundOfFiniteness_M22551
import P.GeometricSumLeQuarterTerm_M96272
import P.FilteredLiftPow_M58054

namespace w_arith.triple_place_condition
open E MultivariatePolynomialCoefficients

section
variable (hS : bounded_period_expansion four_parameter_polynomial_complexity_bound) (hL : PrimePowerResidues.logarithmic_bound_condition_2)
include hS hL

theorem uniform_differential_cardinality_bound : Tow_100.uniform_cardinality_bound DifferentialHypotheses prime_residue_bound_of_binary_bound :=
  Tow_100.weighted_order_bound_holds _ (ConstantTuple_1.PolynomialCoordinates_4.logarithmic_bound_of_finiteness ConstantTuple_1.PolynomialCoordinates_4.finite_cardinality_condition_holds_1 hS _ (finite_log_bound_holds_2 (generator_index hL)))

variable (hC : finite_family_growth_condition_1 ValuationOperatorBounds.dependent_of_analytic_membership ValuationOperatorBounds.level_bound polynomial_complexity_bound_9)
include hC

theorem etale_solution_of_growth (d t : ℕ) : AbcStatement_1.EtaleSolution d (1 / (t + 1)) (finite_family_bound_of_bounds prime_residue_bound_of_binary_bound d t) :=
  embedding_subfield hC _ (uniform_differential_cardinality_bound hS hL) d t

theorem natural_abc_tower_bound (n : ℕ) : AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (10 ^ 6 * (n + 2)) : ℕ) := by
  have e : 5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 10 ^ 6 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := finite_log_estimate_holds_1 n _ _ (triple_place_family_bound_lt_tower 1 n) (etale_solution_of_growth hS hL hC 1 n)
  rwa [e] at h
end

end w_arith.triple_place_condition
