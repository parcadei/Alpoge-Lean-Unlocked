module
public import P.ConjTransposeIntCast_M48087

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma map_int_cast_mul_2 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map ((↑) : ℤ → ℂ) = X.map (↑) * Y.map (↑) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma int_cast_matrix_add (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X + Y).map ((↑) : ℤ → ℂ) = X.map (↑) + Y.map (↑) :=
  Matrix.map_add _ Int.cast_add X Y

private lemma mul_top_left_block (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₁ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_top_right_block (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₂ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_block_bottom_left (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₁ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_block_bottom_right (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₂ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_fractional_transform_identity (P Q : Matrix (Fin g) (Fin g) ℤ) (γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hM : IsUnit (siegel_transform_2 γ₁ τ).det) :
    (P * γ₁.toBlocks₁₁ + Q * γ₁.toBlocks₂₁).map ((↑) : ℤ → ℂ) * τ
        + (P * γ₁.toBlocks₁₂ + Q * γ₁.toBlocks₂₂).map ((↑) : ℤ → ℂ)
      = (P.map (↑) * symplectic_block_factor γ₁ τ + Q.map (↑)) * siegel_transform_2 γ₁ τ := by
  have e : P.map ((↑) : ℤ → ℂ) * symplectic_block_factor γ₁ τ * siegel_transform_2 γ₁ τ
      = P.map (↑) * (γ₁.toBlocks₁₁.map (↑) * τ + γ₁.toBlocks₁₂.map (↑)) := by
    rw [symplectic_block_factor, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  rw [Matrix.add_mul, e, siegel_transform_2]
  simp only [int_cast_matrix_add, map_int_cast_mul_2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem symplectic_block_factor_cocycle {γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h_loc_11100 : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    symplectic_block_factor (γ₂ * γ₁) τ = symplectic_block_factor γ₂ (symplectic_block_factor γ₁ τ) := by
  have hM : IsUnit (siegel_transform_2 γ₁ τ).det := (siegel_transform_det_ne_zero h_loc_11100 hτ).isUnit
  have hnum : (γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (γ₂ * γ₁).toBlocks₁₂.map (↑)
      = (γ₂.toBlocks₁₁.map (↑) * symplectic_block_factor γ₁ τ + γ₂.toBlocks₁₂.map (↑)) * siegel_transform_2 γ₁ τ := by
    rw [mul_top_left_block, mul_top_right_block]
    exact block_fractional_transform_identity _ _ γ₁ τ hM
  have hden : siegel_transform_2 (γ₂ * γ₁) τ = siegel_transform_2 γ₂ (symplectic_block_factor γ₁ τ) * siegel_transform_2 γ₁ τ := by
    rw [siegel_transform_2, siegel_transform_2, mul_block_bottom_left, mul_block_bottom_right]
    exact block_fractional_transform_identity _ _ γ₁ τ hM
  have e : symplectic_block_factor (γ₂ * γ₁) τ = ((γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ
      + (γ₂ * γ₁).toBlocks₁₂.map (↑)) * (siegel_transform_2 (γ₂ * γ₁) τ)⁻¹ := rfl
  rw [e, hnum, hden, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (siegel_transform_2 γ₁ τ),
    mul_nonsing_inv _ hM, Matrix.one_mul]
  rfl

end w_arith.AbelianHeights_1
