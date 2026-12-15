module
public import P.ExtensionDegreeBudget_M35475

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

private theorem log_add_one_le_sqrt {u : ℝ} (hu : 0 ≤ u) : Real.log (u + 1) ≤ Real.sqrt u := by
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.sum_le_exp_of_nonneg hs0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  rw [Real.log_le_iff_le_exp (by linarith)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 3 / 2))]

theorem finite_log_sum_bound_2 : polynomial_degree_condition_145 := by
  intro u a b hu hb h
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : u ≤ a + b * Real.sqrt u := by
    linarith [mul_le_mul_of_nonneg_left (log_add_one_le_sqrt hu) hb]
  nlinarith [sq_nonneg (b - Real.sqrt u)]

end w_arith.Roth_1.Subspace_1
