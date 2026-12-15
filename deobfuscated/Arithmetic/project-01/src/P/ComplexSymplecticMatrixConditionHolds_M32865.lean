module

public import P.ArithmeticAction_M97218

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace FiniteMatrixOperators.DisjointConjugateSupports

open Matrix

theorem map_int_cast_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem map_int_cast_zero {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem map_int_cast_sub_1 {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem int_matrix_cast_neg {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem int_matrix_cast_mul {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def elementary_block_matrix (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem translation_mem_symplectic_group (g : ℕ) (k : ℤ) :
    elementary_block_matrix g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [elementary_block_matrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem mixed_polynomial_condition_holds : mixed_polynomial_condition := by
  intro g k
  refine ⟨elementary_block_matrix g k, translation_mem_symplectic_group g k, fun τ => ?_⟩
  simp only [arithmeticAction_1, exists_common_polynomial_denominator, elementary_block_matrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, map_int_cast_one, map_int_cast_zero,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def lift_square_matrix {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem diagonal_lift_mem_symplectic_group {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    lift_square_matrix U ∈ symplecticGroup (Fin g) ℤ := by
  rw [lift_square_matrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem admissible_residue_holds : admissible_residue := by
  intro g U hU
  refine ⟨lift_square_matrix U, diagonal_lift_mem_symplectic_group U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← int_matrix_cast_mul, mul_nonsing_inv U hU, map_int_cast_one]
  simp only [arithmeticAction_1, exists_common_polynomial_denominator, lift_square_matrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, map_int_cast_zero, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def augmented_integer_matrix (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem projection_transpose_eq (g : ℕ) : (augmented_integer_matrix g)ᵀ = augmented_integer_matrix g := by
  simp [augmented_integer_matrix, transpose_single]

theorem projection_mul_self_1 (g : ℕ) : augmented_integer_matrix g * augmented_integer_matrix g = augmented_integer_matrix g := by
  simp [augmented_integer_matrix]

def augmented_integer_block_matrix (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - augmented_integer_matrix g) (-augmented_integer_matrix g) (augmented_integer_matrix g) (1 - augmented_integer_matrix g)

theorem partial_inversion_mem_symplectic_group (g : ℕ) : augmented_integer_block_matrix g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := projection_mul_self_1 g
  rw [augmented_integer_block_matrix, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, projection_transpose_eq]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def complex_square_matrix_transform {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem map_int_cast_eq_single (g : ℕ) : (augmented_integer_matrix g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [augmented_integer_matrix, single_apply, h]

theorem denominator_eq_block_matrix {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    exists_common_polynomial_denominator (augmented_integer_block_matrix g) τ = complex_square_matrix_transform τ := by
  have h1 : (1 - augmented_integer_matrix g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [map_int_cast_sub_1, map_int_cast_one, map_int_cast_eq_single]
  rw [exists_common_polynomial_denominator, augmented_integer_block_matrix, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, map_int_cast_eq_single, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [complex_square_matrix_transform]
    · simp [complex_square_matrix_transform, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [complex_square_matrix_transform, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem block_matrix_det {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (complex_square_matrix_transform τ).det = τ 0 0 := by
  have hU : (complex_square_matrix_transform τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [complex_square_matrix_transform, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [complex_square_matrix_transform, Fin.succ_ne_zero]

theorem projection_complement_mul_apply {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem projection_fractional_transform {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    period_matrix_transform τ * complex_square_matrix_transform τ =
      (1 - augmented_integer_matrix g).map ((↑) : ℤ → ℂ) * τ + (-augmented_integer_matrix g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - augmented_integer_matrix g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [map_int_cast_sub_1, map_int_cast_one, map_int_cast_eq_single]
  have h2 : (-augmented_integer_matrix g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [int_matrix_cast_neg, map_int_cast_eq_single]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, projection_complement_mul_apply, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [period_matrix_transform, complex_square_matrix_transform, Fin.succ_ne_zero]
    field_simp
  · simp [period_matrix_transform, complex_square_matrix_transform, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [period_matrix_transform, complex_square_matrix_transform, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [period_matrix_transform, complex_square_matrix_transform, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem complex_symplectic_matrix_condition_holds : complex_symplectic_matrix_condition := by
  intro g
  refine ⟨augmented_integer_block_matrix g, partial_inversion_mem_symplectic_group g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [denominator_eq_block_matrix, block_matrix_det]
  · have dif_105 : IsUnit (complex_square_matrix_transform τ).det := by
      rw [block_matrix_det]
      exact Ne.isUnit h
    rw [arithmeticAction_1, denominator_eq_block_matrix, augmented_integer_block_matrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← projection_fractional_transform τ h]
    exact mul_nonsing_inv_cancel_right _ _ dif_105

end FiniteMatrixOperators.DisjointConjugateSupports
