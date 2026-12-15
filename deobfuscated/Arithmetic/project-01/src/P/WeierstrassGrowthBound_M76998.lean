module
public import P.SzpiroIndex_M26041
public import P.IntegralWeierstrassCurve_M25206

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

def weierstrass_growth_bound (C : ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (3 * C (4 * n + 5) + 14) * (12 * n + 18) ^ 2

def weierstrass_growth_condition_1 : Prop :=
  ∀ C : ℕ → ℕ, szpiro_uniform_bound C → ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (weierstrass_growth_bound C n)

def real_weierstrass_condition_3 : Prop := ∀ C : ℕ → ℕ, Computable C → Computable (weierstrass_growth_bound C)

def real_weierstrass_bound : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea_1 W ≤ 1152 * π * complex_curve_height W ^ (-(1 / 6 : ℝ)) * (1 + log (complex_curve_height W / ‖W.Δ‖))

def weierstrass_height_condition_17 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal_1 W ∧
      weierstrass_conductor_1 W ≤ 4 * naturalRadical_1 (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightInt_1 W + (log 8 / 6 + (2 + η) *
        (1 / 2 * log (1152 * π) + η / (6 * (2 + η)) / 2 - 1 / 2 -
          1 / 2 * log (η / (6 * (2 + η)))))

def real_weierstrass_condition_2 : Prop := exists_integral_curve_change_of_coprime_sum → sharp_szpiro_inequality → real_weierstrass_bound → weierstrass_height_condition_17

def real_curve_bound_1 : Prop := weierstrass_height_condition_17 → weierstrass_growth_condition_1

end Corollaries_1
