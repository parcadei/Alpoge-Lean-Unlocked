module
public import P.ThetaPhaseFactor_M12408

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def theta_summand_10 (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℤ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let x : Fin g → ℂ := fun j => ((r j + N * ℓ j : ℤ) : ℂ)
    exp (Real.pi * I / N * (x ⬝ᵥ Ω *ᵥ x))

def complex_matrix_condition_3 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (e : ℕ) (α : Fin g → Fin (M ^ 2)) (u : (Fin g → Fin (e + 2)) → ℂ),
      (∀ b : Fin g → Fin ((e + 1) * M ^ 2), ∑ k, u k *
        theta_summand_10 ((e + 1) * (e + 2) * M ^ 2) Ω (fun j => ((e : ℤ) + 1) *
          ((α j : ℤ) + (M : ℤ) ^ 2 * (k j : ℤ)) - ((e : ℤ) + 2) * (b j : ℤ)) = 0) →
      u = 0

def complex_matrix_condition_7 : Prop :=
  complex_matrix_condition_3 → theta_phase_factor_delta_expansion

end w_arith.AbelianHeights_1
