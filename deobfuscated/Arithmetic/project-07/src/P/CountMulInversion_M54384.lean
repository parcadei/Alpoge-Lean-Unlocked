module
public import P.Count_M54810

@[expose] public section

namespace ModularMatrixArithmetic

private lemma map_int_cast_mul_2 {p : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map (Int.cast : ℤ → ZMod p) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma map_inversion_matrix {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod p) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma inversion_mul_mapped_inverse {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma inversion_mul_inverse :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma inverse_mul_inversion :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem count_mul_inversion (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    count_1 p (g * !![0, -1; 1, 0]) T = count_1 p g T := by
  classical
  unfold count_1
  refine Finset.card_nbij' (fun M => Matrix.of.symm (Matrix.of M * !![0, 1; -1, 0]))
    (fun M => Matrix.of.symm (Matrix.of M * !![0, -1; 1, 0])) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, dif_105, is_unit_of_matrix_base_change⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, dif_105]
    · simp only [Equiv.apply_symm_apply, map_int_cast_mul_2, is_unit_of_matrix_base_change, mul_assoc, inversion_mul_mapped_inverse]
      exact mul_one g
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, dif_105, is_unit_of_matrix_base_change⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, dif_105]
    · simp only [Equiv.apply_symm_apply, map_int_cast_mul_2, is_unit_of_matrix_base_change, map_inversion_matrix]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, inverse_mul_inversion, Matrix.mul_one,
      Equiv.symm_apply_apply]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, inversion_mul_inverse, Matrix.mul_one,
      Equiv.symm_apply_apply]

end ModularMatrixArithmetic
