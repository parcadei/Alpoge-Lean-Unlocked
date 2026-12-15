import P.NumberFieldPolynomialStatement_M86019

namespace w_arith.SmoothCurve_1
open Module NumberField

def sharp_mordell_growth_condition (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → mordell_parameter_condition γ n coefficient_height_bound_2 ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.prime_matrix_condition_of_siegel_geometry = γ → P.residue_degree_eq_finrank_of_surjective = n - 1 → coefficient_height_bound_2 F P ≤ (1 + ε) * P.conductor_1 + G s

theorem sharp_mordell_growth_of_sharp_mordell_bound {G : ℕ → ℕ} (scaled_ball_mean_le_integral : sharp_mordell_bound_condition G) : sharp_mordell_growth_condition G := by
  refine fun γ n hn hyp => ⟨sharp_mordell_condition_holds_1 γ n hn hyp, fun r s ε hr hs hε F _ _ deg P gen e => ?_⟩
  have h₁ := sharp_mordell_bound_of_scaled_estimate exists_field_model_of_saturation sharp_mordell_conjecture_holds_2 scaled_ball_mean_le_integral s F P (deg.trans hr) (by omega) (by omega)
  have h₂ : 1 / ((s : ℝ) + 1) ≤ ε := by rwa [div_le_iff₀ (by positivity)]
  nlinarith [P.conductor_nonneg]

end w_arith.SmoothCurve_1
