module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

def integral_weierstrass_curve_2 (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

def exists_integral_curve_change_of_coprime_sum : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal_1 W ∧
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C • (integral_weierstrass_curve_2 a b).baseChange ℚ) ∧
      (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧ weierstrass_conductor_1 W ≤ 4 * naturalRadical_1 (a * b * c)

def integral_weierstrass_conductor_height_bounds : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal_1 W ∧
      (∃ C' : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C' • (integral_weierstrass_curve_2 a b).baseChange ℚ) ∧
      weierstrass_conductor_1 W ≤ 4 * naturalRadical_1 (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightInt_1 W + C

def real_weierstrass_condition_4 : Prop := exists_integral_curve_change_of_coprime_sum → sharp_szpiro_inequality → complex_curve_area_height_bound → integral_weierstrass_conductor_height_bounds

def real_weierstrass_bound_1 : Prop := integral_weierstrass_conductor_height_bounds → two_cubic_sharp_szpiro_conjecture → SmoothHypersurfaceEstimates

end Corollaries_1
