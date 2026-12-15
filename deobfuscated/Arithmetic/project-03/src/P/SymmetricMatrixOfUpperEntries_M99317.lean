module
public import P.ThetaCoordinateApply_M16806

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def upper_triangular_entries (τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangular_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem symmetric_matrix_of_upper_entries {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    symmetric_matrix_of_upper (upper_triangular_entries τ) = τ := by
  ext i j
  rw [symmetric_matrix_of_upper_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [upper_triangular_entries, h.le, not_le.2 h, h.ne]
  · simp only [upper_triangular_entries, le_refl, dite_true, ite_true]
    ring
  · simp [upper_triangular_entries, h.le, not_le.2 h, h.ne, hτ.apply i j]

def weighted_matrix_action (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : polynomial_grid g → ℂ) : polynomial_grid g → ℂ :=
  fun o => o.elim (x none * factor (matrix_of_coordinates x)) fun p => upper_triangular_entries (act (matrix_of_coordinates x)) p

theorem matrix_of_weighted_action {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : polynomial_grid g → ℂ) :
    matrix_of_coordinates (weighted_matrix_action act factor x) = act (matrix_of_coordinates x) := by
  exact symmetric_matrix_of_upper_entries (hact _ (symmetric_matrix_of_upper_is_symm _))

theorem weighted_action_none (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : polynomial_grid g → ℂ) :
    weighted_matrix_action act factor x none = x none * factor (matrix_of_coordinates x) := rfl

def period_matrix_first_pivot_transform (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def period_coordinate_transform_1 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def period_matrix_value (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end w_arith.AbelianHeights_1
