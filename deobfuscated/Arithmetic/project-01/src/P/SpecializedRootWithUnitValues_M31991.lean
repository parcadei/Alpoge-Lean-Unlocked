module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.subfield_valuation_restriction_condition
open Polynomial
open scoped NNReal

def specialized_root_with_unit_values : Prop := ∀ (F : Type) [Field F] [Algebra base_field F] (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (y : F) (Q G : (MvPolynomial (Fin g) base_field)[X]),
  (∀ c, v (algebraMap base_field F c) = s.v c) → (∀ i, v (T i) ≤ 1) → v y ≤ 1 →
  (∀ k d, s.v ((Q.coeff k).coeff d) ≤ 1) → (∀ k d, s.v ((G.coeff k).coeff d) ≤ 1) →
  Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 → v (MvPolynomial.aeval T Q.leadingCoeff) = 1 →
  v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 →
  ∃ (t : Fin g → base_field) (η : base_field), (∀ i, s.v (t i) ≤ 1) ∧ s.v η ≤ 1 ∧ (Q.map (MvPolynomial.eval t)).eval η = 0 ∧
    s.v (MvPolynomial.eval t Q.leadingCoeff) = 1 ∧ s.v ((G.map (MvPolynomial.eval t)).eval η) = 1

def eventually_chart_map_compatible : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (w : Valuation L ℝ≥0) (q : L[X]) (e : L) (ρ : ℝ≥0),
  q.Monic → (∀ i, w (q.coeff i) ≤ 1) → w e ≤ 1 → w (q.eval e) ≤ ρ → ρ < 1 → w (q.derivative.eval e) = 1 →
  ∃ z, q.IsRoot z ∧ w (e - z) ≤ ρ ∧ w (q.derivative.eval z) = 1

end w_arith.AbelianHeights_1.Dual.subfield_valuation_restriction_condition
