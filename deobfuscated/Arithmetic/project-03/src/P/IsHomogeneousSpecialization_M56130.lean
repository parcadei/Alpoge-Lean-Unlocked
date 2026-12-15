module
public import P.ExistsIntegralCurveOnCompact_M05225
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion

def is_homogeneous_specialization : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n →
    (∀ c : k, invariant_under_translation (directional_polynomial_pair n v H₁ H₂) (c • v)) ∧
      ∀ w : Fin g → k, invariant_under_translation H₁ w → invariant_under_translation H₂ w →
        invariant_under_translation (directional_polynomial_pair n v H₁ H₂) w

end w_arith.tower_pairing_criterion
