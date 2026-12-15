module
public import P.ThetaMultiplierSqMulDetEqOne_M46673

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

def matrix_group_condition_2 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * the_102 M τ z c) →
            IsUnit (siegel_action_denominator γ τ).det ∧ A = (siegel_action_denominator γ τ)⁻¹ᵀ

def matrix_group_condition : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, the_102 M (siegel_action γ τ) (A *ᵥ z) c = h z * the_102 M τ z c) →
            h 0 ^ 2 = (siegel_action_denominator γ τ).det

end w_arith.AbelianHeights_1

