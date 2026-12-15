module
public import P.FinitePlaceOrder_M73732

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField Real Module AbcStatement_1

def weierstrass_arithmetic_condition_6 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (local_weierstrass_weight a b c x + log |(discr F : ℝ)| / d) + C

def weierstrass_arithmetic_condition_2 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * local_weierstrass_weight a b c x + A * (1 + log |(discr F : ℝ)|)

def weierstrass_height_condition_2 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (projective_height W + log |(discr F : ℝ)| / d) + C

def weierstrass_arithmetic_condition_25 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * projective_height W + A * (1 + log |(discr F : ℝ)|)

def weierstrass_height_hypothesis_1 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => local_weierstrass_exponent v W).Finite ∧
        weierstrass_global_height W ≤ (6 + ε) * (weierstrass_local_height W + log |(discr F : ℝ)| / d) + C

def weierstrass_arithmetic_condition_21 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => local_weierstrass_exponent v W).Finite ∧
        weierstrass_global_height W ≤ (6 + ε) * weierstrass_local_height W + A * (1 + log |(discr F : ℝ)|)

end w_arith.IntegralWeierstrassModels_2
