module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def Siegel_1 (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev Der_100 (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def the_102 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : Der_100 g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
      2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

def theta_value_at_level (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) : ℂ :=
  the_102 M τ 0 c

abbrev upper_triangular_indices (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def upper_triangular_basis_matrix (p : upper_triangular_indices g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def period_upper_entry (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M)
    (p : upper_triangular_indices g) : ℂ :=
  deriv (fun t : ℂ => theta_value_at_level M (τ + t • upper_triangular_basis_matrix p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (upper_triangular_indices g) → Der_100 g M

def derivation_divergence (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (upper_triangular_indices g) =>
    t.elim (theta_value_at_level M τ (f s)) fun p => period_upper_entry M τ (f s) p).det

def matrix_size_bound_3 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def embedded_coordinate_condition {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

def relative_height (L : Type) {L' ι : Type} [Field L] [Field L'] [NumberField L'] [Algebra L L']
    [Finite ι]
    (w : ι → L') : ℝ :=
  logHeight w / finrank L L'

end w_arith.AbelianHeights_1
