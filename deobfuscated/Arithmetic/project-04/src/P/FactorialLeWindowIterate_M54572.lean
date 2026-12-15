module
public import P.Jump_M35996

@[expose] public section

namespace w_arith.MonotoneChainCompleteness.valuation_product_condition_2
open w_arith.V.EffectiveForm_1

variable {G G' : ℕ → ℕ}

private theorem factorial_le_window_iterate (h : Num_100 G) (g d : ℕ) : 2 * d * g.factorial ≤ G^[2] (g + d) := by
  have h₁ : d + d ≤ G^[1] (g + d) := h.lev_100 (i := 0) (by change d ≤ g + d; omega) (by change d ≤ g + d; omega)
  exact h.mat_101 (i := 1) (by omega) (h.factorial_mul_exp_pow_le (i := 0) (by change g ≤ g + d; omega))

private theorem log_factorial_bound (a d g n : ℕ) (hn : a + 2 * d * g.factorial ≤ n) :
    (a : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ n := by
  have exh_100 : Real.log (g.factorial : ℝ) ≤ g.factorial := Real.log_le_self (by positivity)
  have hn' : ((a + 2 * d * g.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn'
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left exh_100 hd]

theorem iterate_growth_bounds_1 (hL : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + d) ∧ G (g + 1) ≤ G^[2] (g + d) ∧ d ≤ G^[2] (g + d) ∧
      G^[7] (g + 1) ≤ G' (g + d) ∧ G (G^[2] (g + d)) ≤ G' (g + d) ∧
      (G (G^[2] (g + d)) : ℝ) + 2 * d * Real.log (g.factorial : ℝ) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + d) := h.1 (by omega)
  have hgd := h.le_iterate_of_growth 1 (g + d)
  have h₂ := h.le_iterate_of_growth 2 (g + d)
  have h₃ : G (G^[2] (g + d)) ≤ G^[3] (g + d) := h.apply_le_iterate_succ le_rfl
  refine ⟨h.pow_le_span_bounded_monomials hG (by omega), h.up hG (by norm_num), by omega,
    hL.le (h.iterate_le_size_add_mul le_rfl (by omega)) (by norm_num), hL.le h₃ (by norm_num), ?_⟩
  refine log_factorial_bound _ _ _ _ (hL.le (i := 4) (h.lev_100 (h.up h₃ le_rfl) ?_) (by norm_num))
  exact h.up (factorial_le_window_iterate h g d) (by norm_num)

theorem log_factorial_growth_bound (hL : Lift G G') (g d : ℕ) :
    G (g + 1) ^ (g + 1) ≤ G^[2] (g + 1) ∧ G (g + 1) ≤ G^[2] (g + 1) ∧ G^[7] (g + 1) ≤ G' g ∧
      G (G^[2] (g + 1)) ≤ G' g ∧
      2 * d * Real.log (g.factorial : ℝ) + G (G^[2] (g + 1) + d) ≤ G' (g + d) := by
  have h := hL.1
  have hG : G (g + 1) ≤ G^[1] (g + 1) := le_rfl
  have h₁ := h.le_iterate_of_growth 1 (g + 1)
  have hg : g + 1 ≤ G^[1] g := h.weight_lt_of_boundary_bound g
  have h₂ : G^[2] (g + 1) ≤ G^[3] g := h.iterate_le_iterate_add_1 2 hg
  have h₂' : G^[2] (g + 1) ≤ G^[3] (g + d) := h₂.trans (h.iterate_le_size_add_mul le_rfl (by omega))
  have hd : d ≤ G^[3] (g + d) := by have := h.le_iterate_of_growth 3 (g + d); omega
  have h₅ : G (G^[2] (g + 1) + d) ≤ G^[5] (g + d) := h.apply_le_iterate_succ (h.lev_100 h₂' hd)
  refine ⟨h.pow_le_span_bounded_monomials hG h₁, h.up hG (by norm_num), hL.le (h.iterate_le_iterate_add_1 7 hg) (by norm_num),
    hL.le (h.apply_le_iterate_succ h₂) (by norm_num), ?_⟩
  rw [add_comm]
  refine log_factorial_bound _ _ _ _ (hL.le (i := 6) (h.lev_100 h₅ ?_) (by norm_num))
  exact h.up (factorial_le_window_iterate h g d) (by norm_num)

end w_arith.MonotoneChainCompleteness.valuation_product_condition_2
