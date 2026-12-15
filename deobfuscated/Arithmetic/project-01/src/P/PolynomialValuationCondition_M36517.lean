module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.integral_presentation_of_lifted_basis
open MvPolynomial
open scoped NNReal

def polynomial_valuation_hypothesis_1 : Prop := ∀ (F : Type) [Field F] [Algebra base_field F] (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F), intermediate_valuation_restriction → LocallyScaledValuation s v → IntegralDifferentialBasis v T → ∃ D : Fin g → Derivation base_field F F,
    (∀ i j, D j (T i) = if i = j then 1 else 0) ∧ (∀ j f, v f ≤ 1 → v (D j f) ≤ 1) ∧
      ∀ j f, v f < 1 → v (D j f) < 1

def polynomial_valuation_condition_3 : Prop := ∀ (F : Type) [Field F] [Algebra base_field F] (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (P : MvPolynomial (Fin g) base_field), (∀ c, v (algebraMap base_field F c) = s.v c) → (∀ i, v (T i) ≤ 1) →
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) →
  (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) → (∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j) →
  0 < P.totalDegree → v (aeval T P) < 1 →
    ∃ Q : MvPolynomial (Fin g) base_field, (∀ m, s.v (Q.coeff m) ≤ 1) ∧ (∃ m, s.v (Q.coeff m) = 1) ∧
      Q.totalDegree < P.totalDegree ∧ v (aeval T Q) < 1

end w_arith.AbelianHeights_1.Dual.integral_presentation_of_lifted_basis
