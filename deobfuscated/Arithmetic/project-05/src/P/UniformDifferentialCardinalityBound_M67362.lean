import P.FiniteSetLogBound_M62387
import P.ModelLiftingPrinciples_M94494
import P.HeightBoundOfDegreewiseEstimate_M26213

namespace w_arith.Tow_100

theorem finite_ultrascale_condition : iteration_bound_condition E.RationalUltrascale.exponential_growth_index_of_comparison :=
  fun _ _ hT hτ hι hn => E.RationalUltrascale.prime_condition_of_complexity_bound E.RationalUltrascale.model_lifting_principles_1 hT hτ hι hn

section
variable (hL : logarithmic_sum_bound) (hH : finite_log_condition_1) (hF : finite_log_condition_4) (hT : finite_set_log_bound)
include hL hH hF

theorem uniform_differential_cardinality_bound : uniform_cardinality_bound DifferentialHypotheses prime_residue_bound_of_binary_bound := hH _ (hL _ finite_ultrascale_condition)

theorem etale_solution_degree_step (d t : ℕ) : AbcStatement_1.EtaleSolution d (1 / (t + 1)) (degree_step_bound d t) :=
  hF _ (uniform_differential_cardinality_bound hL hH hF) d t

include hT

theorem degree_step_etale_and_lt_tower (d t : ℕ) : AbcStatement_1.EtaleSolution d (1 / (t + 1)) (degree_step_bound d t) ∧
    degree_step_bound d t < AbcStatement_1.tower_1 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  ⟨etale_solution_degree_step hL hH hF d t, (hT d t).trans_le (E.finite_set_log_bound.tower_monotone 3 (Nat.sub_le _ _))⟩

theorem natural_inequality_tower (hN : finite_log_estimate) (n : ℕ) :
    AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) := by
  have e : 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 2 * 10 ^ 5 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := hN n _ _ (hT 1 n) (etale_solution_degree_step hL hH hF 1 n)
  rwa [e] at h

end

end w_arith.Tow_100
