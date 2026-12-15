module
public import P.ComplexLinearCondition_M36371

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def siegel_factor_condition (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    theta_phase_2 (siegel_action γ τ) 0 0 ((siegel_action_denominator γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (siegel_action_denominator γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * theta_phase_2 τ 0 0 z

def complex_matrix_condition_1 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → matrix_congruence_condition_2 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ s : ℂ, siegel_factor_condition γ τ s →
        s ^ 2 = (siegel_action_denominator γ τ).det

def complex_matrix_condition_14 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → matrix_congruence_condition_2 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ s : ℂ, siegel_factor_condition γ τ s →
        s ^ 2 = c * (siegel_action_denominator γ τ).det

def complex_matrix_phase_condition : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → matrix_congruence_condition_2 K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ, siegel_factor_condition γ τ s ∧
        s ^ 2 = (siegel_action_denominator γ τ).det

def siegel_factor_mul : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ s₁ s₂ : ℂ,
        siegel_factor_condition γ₁ (siegel_action γ₂ τ) s₁ → siegel_factor_condition γ₂ τ s₂ →
          siegel_factor_condition (γ₁ * γ₂) τ (s₁ * s₂)

def complex_matrix_condition_17 : Prop :=
  complex_matrix_condition_14 → complex_matrix_phase_condition → complex_matrix_condition_1

end w_arith.AbelianHeights_1

