module
public import P.PeriodicEntireConstancy_M87756

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def shifted_lattice_theta_series (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) (a : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let u : Fin g → ℂ := fun j => (M : ℂ) * ℓ j + (a j : ℂ) / (k * M)
    exp (Real.pi * I * k * (u ⬝ᵥ Ω *ᵥ u) + 2 * Real.pi * I * k * (u ⬝ᵥ z))

def matrix_derivation_condition : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (k : ℕ), 0 < k → ∀ a : Fin g → ℤ, Differentiable ℂ (shifted_lattice_theta_series M Ω k a) ∧
      ∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
        shifted_lattice_theta_series M Ω k a (z + period_lattice_vector_1 M Ω m) =
          theta_term_on_sum_lattice M Ω k m z * shifted_lattice_theta_series M Ω k a z

def matrix_differential_relation : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (k : ℕ), 0 < k → ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + period_lattice_vector_1 M Ω m) = theta_term_on_sum_lattice M Ω k m z * F z) →
    ∃ c : (Fin g → Fin (k * M ^ 2)) → ℂ,
      ∀ z, F z = ∑ a, c a * shifted_lattice_theta_series M Ω k (fun j => (a j : ℤ)) z

def theta_series_product_expansion : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (e : ℕ) (c : Fin g → ℤ),
    ∃ coeff : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ, ∀ z,
      shifted_lattice_theta_series M Ω (e + 2) c z = ∑ a, ∑ b, coeff a b *
        (shifted_lattice_theta_series M Ω 1 (fun j => (a j : ℤ)) z *
          shifted_lattice_theta_series M Ω (e + 1) (fun j => (b j : ℤ)) z)

def matrix_derivative_condition : Prop :=
  matrix_derivation_condition → matrix_differential_relation → theta_series_product_expansion →
    theta_section_product_decomposition

end w_arith.AbelianHeights_1
