module
public import P.RationalEvaluationOfDenomNeZero_M29231
public import P.ExistsPolynomialRepresentation_M04584

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

theorem bombieri_lang_of_degree_height (hF : pole_bound_height_hypothesis) (G : ℕ → ℕ) (h : degree_height_condition_1 G) :
    chart_fiber_height_condition := by
  intro P m k N f exh_100 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := hF P m k N f exh_100
  obtain ⟨g, q, p, hg, hbg, h_arg_9734, hp, hq, hqp⟩ :=
    exists_polynomial_representation P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := rational_evaluation_of_denom_ne_zero P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_lt_626 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_diff_80 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg h_arg_9734 hp hqp F y hy with hex' | hle
  · rw [h_diff_80] at hex'
    exact absurd hex' hex
  · rw [h_diff_80] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

end w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound
