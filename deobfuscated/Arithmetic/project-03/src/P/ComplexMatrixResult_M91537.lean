module
public import P.SymplecticLevelCondition_M20477

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma cast_block_translation (B : Matrix (Fin g) (Fin g) ℤ) :
    (fromBlocks 1 (2 • B) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
        (Int.cast : ℤ → ℂ) =
      fromBlocks 1 (2 • B.map (Int.cast : ℤ → ℂ)) 0 1 := by
  rw [fromBlocks_map]
  congr 1
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one
  · ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rfl
  · exact (Matrix.map_zero _ Int.cast_zero).trans rfl
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma period_transform_translation_eq_one (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_action_denominator (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [siegel_action_denominator, cast_block_translation, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma siegel_action_even_translation (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_action (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [siegel_action, period_transform_translation_eq_one, cast_block_translation]
  simp

private lemma cast_integer_quadratic_form (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complex_of_integer_vector n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ complex_of_integer_vector n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [complex_of_integer_vector, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma theta_phase_even_translation (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    theta_phase_2 (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = theta_phase_2 τ 0 0 z := by
  unfold theta_phase_2
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : complex_of_integer_vector n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ complex_of_integer_vector n =
      complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      cast_integer_quadratic_form, nsmul_eq_mul]
    push_cast
    ring
  have bounded_field_representation_one : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), bounded_field_representation_one, mul_one]

private lemma siegel_imaginary_identity : Siegel_1 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem complex_matrix_result_1 : representation_condition_2 := by
  intro g B _
  refine ⟨I • 1, siegel_imaginary_identity, 1, ?_, ?_⟩
  · intro z
    rw [siegel_action_even_translation, period_transform_translation_eq_one, cast_block_translation, theta_phase_even_translation]
    simp
  · rw [period_transform_translation_eq_one]
    simp

end w_arith.AbelianHeights_1

