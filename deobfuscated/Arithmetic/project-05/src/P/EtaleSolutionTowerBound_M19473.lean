import P.UniformDifferentialCardinalityBound_M67362
import P.FilteredLiftPow_M58054
import P.EmbeddingSubfield_M66607
import P.FiniteLogEstimateHolds_M26577
import P.FilteredLiftPow_M91305
import P.FilteredLiftComparisonConstant_M49628
import P.LogarithmicSumBound_M75414

namespace w_arith.Tow_100
open AbcStatement_1

theorem etale_solution_tower_bound (d t : ℕ) : EtaleSolution d (1 / (t + 1)) (degree_step_bound d t) ∧
    degree_step_bound d t < tower_1 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  degree_step_etale_and_lt_tower ConstantTuple_1.Sized_1.logarithmic_sum_bound_1 weighted_order_bound_holds embedding_subfield (finite_log_bound_iterate_jump natural_number_criterion) d t

theorem etale_solution_tower (d t : ℕ) : EtaleSolution d (1 / (t + 1)) (tower_1 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ) :=
  fun F _ _ hF x h0 h1 => ((etale_solution_tower_bound d t).1 F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (etale_solution_tower_bound d t).2.le) (zero_le_one.trans (translated_modular_norm.one_le_number_field_log_bound_1 F))))

theorem tower_natural_inequality (n : ℕ) : NaturalInequalityAt_1 (1 / (n + 1)) (tower_1 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) :=
  natural_inequality_tower ConstantTuple_1.Sized_1.logarithmic_sum_bound_1 weighted_order_bound_holds embedding_subfield (finite_log_bound_iterate_jump natural_number_criterion) finite_log_estimate_holds_1 n

end w_arith.Tow_100
