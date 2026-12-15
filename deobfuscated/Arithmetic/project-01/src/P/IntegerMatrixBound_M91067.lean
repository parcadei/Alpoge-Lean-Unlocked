module
public import P.DifferentiableThetaValue_M84769

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

private lemma map_one_eq_block_identity (g : ℕ) :
    (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.cast : ℤ → ℂ) =
      fromBlocks 1 0 0 1 := by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.fromBlocks_one]

theorem integer_matrix_bound : siegel_action_one_identity := by
  intro g τ
  rw [siegel_action, siegel_action_denominator, map_one_eq_block_identity, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

end w_arith.AbelianHeights_1

