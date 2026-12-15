module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

noncomputable def weierstrass_real_bound_1 (c γ d : ℕ) (κ a : ℝ) : ℝ :=
  (10 ^ 50 * (c + 1) * (d * (γ + 1) * (1 + a) / (1 - 5 * κ / 6)) ^ 2) ^ (8 * (γ + 1))

def parameter_bound_condition_1 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → number_field_height_bound_with_two_constants F κ a →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrass_curve_condition_1 W → p.Prime →
      weierstrass_real_bound_1 c γ (finrank ℚ F) κ a < p → mod_prime_surjectivity W p

def parameter_growth_condition (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → number_field_height_bound_with_two_constants F κ a →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      weierstrass_real_bound_1 c γ (finrank ℚ F) κ a < p → embedded_tuple_valuation_approximation W₁ W₂ p → weierstrass_curve_relation_1 W₁ W₂

end Corollaries_1
