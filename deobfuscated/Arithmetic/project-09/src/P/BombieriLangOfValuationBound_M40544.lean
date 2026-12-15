module
public import P.RationalEvaluationOfDenomNeZero_M29231
public import P.ExistsPolynomialRepresentation_M04584

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

theorem bombieri_lang_of_valuation_bound (hF : pole_bound_height_hypothesis) (G : ℕ → ℕ) (h : height_comparison_principle G) :
    parameter_fiber_height_bound_condition := by
  intro P m k N f exh_100 ε hε
  obtain ⟨g₁, T, hb₁, h_arg_8358⟩ := hF P m k N f exh_100
  obtain ⟨g, q, p, hg, hb, hfr, hpb, hq, hp⟩ :=
    exists_polynomial_representation P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_arg_8358
  obtain ⟨U, hU⟩ := rational_evaluation_of_denom_ne_zero P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hfr hpb hp F y hy with hE | noe_100
  · exact absurd hE hex
  · have h_lt_626 : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h_lt_626
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

end w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound
