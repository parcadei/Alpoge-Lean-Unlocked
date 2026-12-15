module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.is_valuation_preserving

open Module Polynomial
open scoped NNReal

def locally_scaled_valuation_of_power_basis : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (p : ℕ) (y : F)
  (β : ℕ → base_field) (u : E), 0 < p → LocallyScaledValuation s (v.comap (algebraMap E F)) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap base_field F (β j) * y ^ j = algebraMap E F u →
  (∀ x : F, ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) →
  (∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
    Finset.univ.sup fun j => v (algebraMap E F (a j))) →
  LocallyScaledValuation s v

def root_valuation_bound_3 : Prop := forall_field_towers fun E F _ _ _ _ _ _ => ∀ (v : Valuation F ℝ≥0) (g p : ℕ) (T : Fin g → E)
  (i : Fin g) (y : F) (β : ℕ → base_field), intermediate_valuation_restriction → FiniteDimensional E F →
  IntegralDifferentialBasis (v.comap (algebraMap E F)) T → v y ≤ 1 → (∀ j < p, v (algebraMap base_field F (β j)) ≤ 1) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap base_field F (β j) * y ^ j = algebraMap E F (T i) →
  (∀ x : F, v x ≤ 1 → ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ) ∧
    ∀ j, v (algebraMap E F (a j)) ≤ 1) →
  IntegralDifferentialBasis v (Function.update (algebraMap E F ∘ T) i y)

end w_arith.AbelianHeights_1.Dual.is_valuation_preserving
