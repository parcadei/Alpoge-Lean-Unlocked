module
public import P.ExplicitInequalities_M28577
public import P.UniformBombieriLang_M84141
public import P.ExistsHeightPairAndMatrixConvexity_M67226

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

theorem bombieri_lang_height_of_valuation (G : ℕ → ℕ) (h : linear_valuation_error_bound G) :
    parameter_fiber_height_bound_condition := by
  intro P m k N f exh_100 ε hε
  obtain ⟨g₁, T, hb₁, h_arg_8358⟩ := exists_height_pair_and_matrix_convexity P m k N f exh_100
  obtain ⟨g, q, p, hg, hb, -, hpb, hq, hp⟩ :=
    exists_polynomial_representation P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_arg_8358
  obtain ⟨U, hU⟩ := rational_evaluation_of_denom_ne_zero P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb exh_100 hpb hp F y hy with hE | noe_100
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

theorem bombieri_lang_condition_of_valuation (G : ℕ → ℕ) (h : coset_valuation_error_bound G) :
    chart_fiber_height_condition := by
  intro P m k N f exh_100 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := exists_height_pair_and_matrix_convexity P m k N f exh_100
  obtain ⟨g, q, p, hg, hbg, -, hp, hq, hqp⟩ :=
    exists_polynomial_representation P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := rational_evaluation_of_denom_ne_zero P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_lt_626 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_diff_80 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg exh_100 hp hqp F y hy with hex' | hle
  · rw [h_diff_80] at hex'
    exact absurd hex' hex
  · rw [h_diff_80] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

theorem logarithmic_height_of_valuation (G : ℕ → ℕ) (h : arithmetic_valuation_comparison G) :
    coordinate_log_height_of_independent_ratios := by
  intro P m f _ exh_100 hind
  obtain ⟨g, T, hb, -⟩ := exists_height_pair_and_matrix_convexity P m 0 (P.n + 1) f exh_100
  obtain ⟨U, _, hU⟩ := exists_coordinate_subalgebra P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb exh_100 hind F _ (point_specialization_of_base_change P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end w_arith.log_derivative_unit_det_criterion
