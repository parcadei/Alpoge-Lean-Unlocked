module
public import P.ConjTransposeIntCast_M48087
public import P.SymmetricMatrixOfUpperEntries_M99317
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def integral_block_matrix_1 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (Matrix.single 0 0 k) 0 1

def integral_block_matrix_or_identity (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

def integral_period_matrix (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - Matrix.single 0 0 1) (-Matrix.single 0 0 1) (Matrix.single 0 0 1) (1 - Matrix.single 0 0 1)


private lemma map_single_int_cast {n : ℕ} (a : ℤ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a).map ((↑) : ℤ → ℂ) = Matrix.single 0 0 (a : ℂ) := by
  ext i j
  simp [Matrix.single_apply]

private lemma mul_single_projection {n : ℕ} :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℤ)) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem integral_block_symplectic (k : ℤ) : integral_block_matrix_1 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [integral_block_matrix_1, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, by simp⟩

theorem integral_block_action (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    symplectic_block_factor (integral_block_matrix_1 g k) τ = τ + Matrix.single 0 0 (k : ℂ) := by
  simp [symplectic_block_factor, siegel_transform_2, integral_block_matrix_1, map_single_int_cast]

private lemma inv_map_int_inverse {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : (U * U⁻¹).map (Int.castRingHom ℂ) = 1 := by
    rw [Matrix.mul_nonsing_inv U hU]
    simp
  rw [Matrix.map_mul] at h
  exact h

theorem unimodular_block_symplectic {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    integral_block_matrix_or_identity U ∈ symplecticGroup (Fin g) ℤ := by
  rw [integral_block_matrix_or_identity, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simpa using Matrix.mul_nonsing_inv U hU

theorem unimodular_block_action {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplectic_block_factor (integral_block_matrix_or_identity U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  simp [symplectic_block_factor, siegel_transform_2, integral_block_matrix_or_identity, inv_map_int_inverse hU, Matrix.transpose_map]

theorem period_transform_matrix_mem_symplectic_group : integral_period_matrix g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [integral_period_matrix, SymplecticGroup.fromBlocks_mem_iff]
  have hE := mul_single_projection (n := g)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_mul, Matrix.mul_sub, hE]

private lemma siegel_transform_first_row (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    siegel_transform_2 (integral_period_matrix g) τ = of fun i j => if i = 0 then τ 0 j else (1 : Matrix _ _ ℂ) i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [siegel_transform_2, integral_period_matrix, map_single_int_cast, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.map_sub]
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [siegel_transform_2, integral_period_matrix, map_single_int_cast, Matrix.mul_apply, Matrix.one_apply, hi, hi',
      Matrix.map_sub]

private lemma matrix_transform_first_row (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (integral_period_matrix g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (integral_period_matrix g).toBlocks₁₂.map ((↑) : ℤ → ℂ) =
      of fun i j => if i = 0 then (if j = 0 then -1 else 0) else τ i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [integral_period_matrix, map_single_int_cast, Matrix.mul_apply, Matrix.single_apply, Matrix.map_sub,
      Matrix.sub_mul, eq_comm]
    split_ifs <;> simp
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [integral_period_matrix, map_single_int_cast, Matrix.mul_apply, hi, hi', Matrix.map_sub, Matrix.sub_mul]

theorem det_siegel_transform_eq_first_entry (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (siegel_transform_2 (integral_period_matrix g) τ).det = τ 0 0 := by
  rw [siegel_transform_first_row, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hji : j < i := hij
    simp [hi, Matrix.one_apply, hji.ne']

theorem symplectic_factor_eq_period_transform {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ 0 0 ≠ 0) :
    symplectic_block_factor (integral_period_matrix g) τ = period_matrix_first_pivot_transform τ := by
  have dif_105 : IsUnit (siegel_transform_2 (integral_period_matrix g) τ).det := by
    rw [det_siegel_transform_eq_first_entry]
    exact isUnit_iff_ne_zero.2 hτ
  have hmul : period_matrix_first_pivot_transform τ * siegel_transform_2 (integral_period_matrix g) τ =
      (integral_period_matrix g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (integral_period_matrix g).toBlocks₁₂.map ((↑) : ℤ → ℂ) := by
    rw [siegel_transform_first_row, matrix_transform_first_row]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [period_matrix_first_pivot_transform, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj] <;> field_simp <;> ring
  rw [symplectic_block_factor, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ dif_105]

end w_arith.AbelianHeights_1
