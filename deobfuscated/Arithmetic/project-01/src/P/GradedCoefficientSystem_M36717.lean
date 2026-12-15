module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.power_nonresonance
open Module Polynomial IntermediateField
open scoped NNReal

variable {F : Type} [Field F]

abbrev GradedCoefficientSystem (v : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField v.valuationSubring

def prime_local_projector (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) : GradedCoefficientSystem v :=
  IsLocalRing.residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩

def valuation_invariance_2 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (g : ℕ)
  (t : Fin g → κ) (D : Fin g → Derivation ℤ κ κ), (∀ i j, D i (t j) = if i = j then 1 else 0) →
  Subfield.closure (Set.range (fun y : κ => y ^ p) ∪ Set.range t) = ⊤ →
  ∀ x, (∀ j, D j x = 0) → ∃ y, y ^ p = x

def closure_powers_and_projectors_eq_top : Prop := weighted_extension_compatibility → universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : IntegralValuationFrame s v T), Subfield.closure (Set.range (fun y : GradedCoefficientSystem v => y ^ s.p) ∪
    Set.range fun i => prime_local_projector v (T i) (h.frame.mem i)) = ⊤

def graded_coefficient_valued_extension_condition : Prop := intermediate_valuation_restriction → universal_valuation_condition_1 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : IntegralDifferentialBasis v T), LocallyScaledValuation s v → ∃ D : Fin g → Derivation ℤ (GradedCoefficientSystem v) (GradedCoefficientSystem v),
    (∀ i j, D i (prime_local_projector v (T j) (h.mem j)) = if i = j then 1 else 0) ∧
    ∀ (f : F) (hf : v f ≤ 1) (a : Fin g → F) (ha : ∀ j, v (a j) ≤ 1),
      KaehlerDifferential.D base_field F f = ∑ j, a j • KaehlerDifferential.D base_field F (T j) →
        ∀ j, D j (prime_local_projector v f hf) = prime_local_projector v (a j) (ha j)

end w_arith.AbelianHeights_1.Dual.power_nonresonance
