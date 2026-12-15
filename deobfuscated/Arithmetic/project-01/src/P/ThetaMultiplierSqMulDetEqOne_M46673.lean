module
public import P.PairedThetaEvaluation_M38560
public import P.PolynomialRelationOfMatrixConditions_M47655

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

def theta_multiplier_sq_mul_det_eq_one : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * the_102 M τ z c) →
            h 0 ^ 2 * A.det = 1

end w_arith.AbelianHeights_1
