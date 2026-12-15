module
public import P.ArithmeticIntegralityProperty_M26121

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def PositivityThresholdWith_1 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence_1 k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith_1 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence_1 k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def skolem_bound_condition (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  quaternary_bound_condition A → uniform_polynomial_bound_condition_3 C →
    PositivityThresholdWith_1 (positivity_search_bound_1 A C) ∧ PositivityFiniteWith_1 (combined_growth_bound A C)

def skolem_condition : Prop :=
  rational_abc_inequality_6 → ∀ C : ℕ × ℕ → ℕ, Computable C → uniform_polynomial_bound_condition_3 (fun n d => C (n, d)) →
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith_1 N ∧
      PositivityFiniteWith_1 N'

end w_arith.Roth_1.Subspace_1
