module
public import P.ShiftedLatticeThetaSeries_M94660

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def theta_phase_factor (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (a b c : Fin g → ℤ) : ℂ :=
  if ∀ j, (M : ℤ) ^ 2 ∣ c j - a j - b j then
    ∑' ℓ : Fin g → ℤ, let t : Fin g → ℂ := fun j =>
        (M : ℂ) * ((((c j - a j - b j) / (M : ℤ) ^ 2 : ℤ) : ℂ) + ((e : ℂ) + 2) * ℓ j) +
          (a j : ℂ) / M - (b j : ℂ) / (((e : ℂ) + 1) * M)
      exp (Real.pi * I * ((e : ℂ) + 1) / ((e : ℂ) + 2) * (t ⬝ᵥ Ω *ᵥ t))
  else 0

def complex_matrix_relation : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (e : ℕ) (a b : Fin g → ℤ) (z : Fin g → ℂ),
      shifted_lattice_theta_series M Ω 1 a z * shifted_lattice_theta_series M Ω (e + 1) b z =
        ∑ c : Fin g → Fin ((e + 2) * M ^ 2), theta_phase_factor M Ω e a b (fun j => (c j : ℤ)) *
          shifted_lattice_theta_series M Ω (e + 2) (fun j => (c j : ℤ)) z

def theta_phase_factor_delta_expansion : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (e : ℕ) (c : Fin g → Fin ((e + 2) * M ^ 2)),
    ∃ w : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ,
      ∀ c' : Fin g → Fin ((e + 2) * M ^ 2),
        ∑ a, ∑ b, w a b * theta_phase_factor M Ω e (fun j => (a j : ℤ)) (fun j => (b j : ℤ))
          (fun j => (c' j : ℤ)) = if c' = c then 1 else 0

def complex_matrix_condition_21 : Prop :=
  complex_matrix_relation → theta_phase_factor_delta_expansion → theta_series_product_expansion

end w_arith.AbelianHeights_1
