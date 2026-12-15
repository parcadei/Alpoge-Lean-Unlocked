module
public import P.ModularExpansionCondition_M70882

@[expose] public section

namespace Corollaries_1

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem matrix_pairing_eq_1 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  unfold zmod_two_by_two_matrix_pairing
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem matrix_pairing_comm_1 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : zmod_two_by_two_matrix_pairing X Y = zmod_two_by_two_matrix_pairing Y X := by
  rw [matrix_pairing_eq_1, matrix_pairing_eq_1]
  ring

theorem matrix_pairing_add_left (X X' Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing (X + X') Y = zmod_two_by_two_matrix_pairing X Y + zmod_two_by_two_matrix_pairing X' Y := by
  simp only [matrix_pairing_eq_1, Matrix.add_apply]
  ring

theorem matrix_pairing_add_right_1 (X Y Y' : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing X (Y + Y') = zmod_two_by_two_matrix_pairing X Y + zmod_two_by_two_matrix_pairing X Y' := by
  simp only [matrix_pairing_eq_1, Matrix.add_apply]
  ring

theorem matrix_pairing_smul_right (c : ZMod p) (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing X (c • Y) = c * zmod_two_by_two_matrix_pairing X Y := by
  simp only [matrix_pairing_eq_1, Matrix.smul_apply, smul_eq_mul]
  ring

theorem matrix_pairing_zero (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : zmod_two_by_two_matrix_pairing X 0 = 0 := by
  simp [matrix_pairing_eq_1]

theorem exists_pairing_ne_zero {W : Matrix (Fin 2) (Fin 2) (ZMod p)} (hW : W ≠ 0) :
    ∃ Y, zmod_two_by_two_matrix_pairing Y W ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hW
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [matrix_pairing_eq_1] using h !![0, 0; 0, 1]
  · simpa [matrix_pairing_eq_1] using h !![0, 0; 1, 0]
  · simpa [matrix_pairing_eq_1] using h !![0, 1; 0, 0]
  · simpa [matrix_pairing_eq_1] using h !![1, 0; 0, 0]

theorem sum_matrix_character (W : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing Y W) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [matrix_pairing_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change ((Fintype.card (Fin 2 → Fin 2 → ZMod p) : ℕ) : ℂ) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨Y₀, h_mem_2286⟩ := exists_pairing_ne_zero hW
    let f : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
      { toFun := fun Y => zmod_two_by_two_matrix_pairing Y W
        map_zero' := by rw [matrix_pairing_comm_1, matrix_pairing_zero]
        map_add' := fun Y Y' => matrix_pairing_add_left Y Y' W }
    have hψ : ZMod.stdAddChar.compAddMonoidHom f ≠ 1 := by
      intro h
      have h1 := congrArg (fun ψ : AddChar _ ℂ => ψ Y₀) h
      simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact h_mem_2286 (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

end Corollaries_1
