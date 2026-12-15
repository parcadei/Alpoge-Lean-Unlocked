module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

open AbcStatement_1

theorem analytic_differentiation_property_1 : analytic_estimate_condition_1 := by
  intro h_loc_86 p _ Λ l Y S S' G G' c t s hp hΛ hY hG hG' ht polynomial_criterion_of_level_bounds
  have h_loc_6021 : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → |u.im| ≤ Y + 1 := fun u hu =>
    (Complex.abs_im_le_norm u).trans (hu.trans (by linarith))
  unfold modular_matrix_sum period_matrix_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := h_loc_86 p Λ 0 t (m 0) hp hΛ ht
  have h1 := h_loc_86 p Λ 1 (t + s) (m 1) hp hΛ polynomial_criterion_of_level_bounds
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [((hG.2.2 (m 0)).2 t (h_loc_6021 t ht)).2 h0,
    ((hG'.2.2 (m 1)).2 (t + s) (h_loc_6021 _ polynomial_criterion_of_level_bounds)).2 h1]
  simp only [Fin.prod_univ_two, period_coordinate_pair, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
