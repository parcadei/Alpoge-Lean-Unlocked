module
public import P.SiegelFactorCondition_M49157

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def integral_matrix_phase (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def symplectic_level_condition (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ matrix_congruence_condition_2 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def symplectic_level_two_generation : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    matrix_congruence_condition_2 2 γ → γ ∈ Submonoid.closure {δ | symplectic_level_condition δ}

def representation_condition_2 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ,
      siegel_factor_condition (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (siegel_action_denominator (fromBlocks 1 (2 • B) 0 1) τ).det

def lattice_condition_1 : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ,
      siegel_factor_condition (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (siegel_action_denominator (fromBlocks 1 0 (2 • B) 1) τ).det

def exists_siegel_factor_sq_eq_det_mul_det : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → matrix_congruence_condition_2 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ,
      siegel_factor_condition (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (siegel_action_denominator (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def modular_matrix_condition_25 : Prop :=
  complex_matrix_condition_14 → siegel_factor_mul → symplectic_level_two_generation →
    representation_condition_2 → lattice_condition_1 →
      exists_siegel_factor_sq_eq_det_mul_det → complex_matrix_phase_condition

end w_arith.AbelianHeights_1

