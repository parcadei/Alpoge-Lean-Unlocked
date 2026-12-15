module
public import P.MatrixGroupCondition_M75400
public import P.ThetaValueEqPhase_M04194

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

def complex_linear_condition : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → matrix_congruence_condition_2 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin g → ℂ,
        theta_phase_2 (siegel_action γ τ) 0 0 ((siegel_action_denominator γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (siegel_action_denominator γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (siegel_action_denominator γ τ)⁻¹ᵀ) *ᵥ z)) *
            theta_phase_2 τ 0 0 z ^ 2

end w_arith.AbelianHeights_1

