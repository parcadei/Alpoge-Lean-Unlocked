module

public import P.ConjTransposeIntCast_M48087
public import P.SymmetricMatrixOfUpperEntries_M99317
public import Mathlib.LinearAlgebra.Matrix.Block
public import P.ComplexSymplecticMatrixConditionHolds_M32865

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

variable {g : ℕ}

def integral_block_matrix_1 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (FiniteMatrixOperators.DisjointConjugateSupports.mixed_polynomial_condition_holds g k).choose

theorem integral_block_symplectic (k : ℤ) : integral_block_matrix_1 g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (FiniteMatrixOperators.DisjointConjugateSupports.mixed_polynomial_condition_holds g k).choose_spec.1

theorem integral_block_action (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    symplectic_block_factor (integral_block_matrix_1 g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (FiniteMatrixOperators.DisjointConjugateSupports.mixed_polynomial_condition_holds g k).choose_spec.2 τ

open Classical in
def integral_block_matrix_or_identity (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (FiniteMatrixOperators.DisjointConjugateSupports.admissible_residue_holds g U h).choose else 1

theorem unimodular_block_symplectic {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    integral_block_matrix_or_identity U ∈ symplecticGroup (Fin g) ℤ := by
  rw [integral_block_matrix_or_identity, dif_pos hU]
  exact (FiniteMatrixOperators.DisjointConjugateSupports.admissible_residue_holds g U hU).choose_spec.1

theorem unimodular_block_action {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplectic_block_factor (integral_block_matrix_or_identity U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [integral_block_matrix_or_identity, dif_pos hU]
  exact (FiniteMatrixOperators.DisjointConjugateSupports.admissible_residue_holds g U hU).choose_spec.2 τ

def integral_period_matrix (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (FiniteMatrixOperators.DisjointConjugateSupports.complex_symplectic_matrix_condition_holds g).choose

theorem period_transform_matrix_mem_symplectic_group : integral_period_matrix g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (FiniteMatrixOperators.DisjointConjugateSupports.complex_symplectic_matrix_condition_holds g).choose_spec.1

theorem det_siegel_transform_eq_first_entry (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (siegel_transform_2 (integral_period_matrix g) τ).det = τ 0 0 :=
  ((FiniteMatrixOperators.DisjointConjugateSupports.complex_symplectic_matrix_condition_holds g).choose_spec.2 τ).1

theorem symplectic_factor_eq_period_transform {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    symplectic_block_factor (integral_period_matrix g) τ = period_matrix_first_pivot_transform τ :=
  ((FiniteMatrixOperators.DisjointConjugateSupports.complex_symplectic_matrix_condition_holds g).choose_spec.2 τ).2 h

end w_arith.AbelianHeights_1
