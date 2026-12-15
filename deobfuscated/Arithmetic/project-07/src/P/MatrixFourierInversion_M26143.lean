module
public import P.MatrixPairingEq_M53231

@[expose] public section

namespace Corollaries_1

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem matrix_fourier_inversion (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
        ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X Y) * ZMod.stdAddChar (zmod_two_by_two_matrix_pairing Y Z) * f Z = f (-X) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ Y Z, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X Y) * ZMod.stdAddChar (zmod_two_by_two_matrix_pairing Y Z) * f Z =
      ZMod.stdAddChar (zmod_two_by_two_matrix_pairing Y (X + Z)) * f Z := by
    intro Y Z
    rw [matrix_pairing_add_right_1, AddChar.map_add_eq_mul, matrix_pairing_comm_1 X Y]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_matrix_character, ite_mul, zero_mul, add_eq_zero_iff_neg_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (pow_ne_zero 4 hp) _

end Corollaries_1
