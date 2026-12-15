import P.ConeSwapLeftCast_M02518

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.LT.ComplexMatrices
open Matrix Complex SiegelGeometry

section D
variable {R : Type} {m₁ m₂ n₁ n₂ : ℕ}
def block_diagonal_sum [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

variable [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
@[simp] theorem block_diagonal_sum_cast_add (i : Fin m₁) (j : Fin n₁) : block_diagonal_sum A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [block_diagonal_sum]
@[simp] theorem block_diagonal_sum_upper_right (i : Fin m₁) (j : Fin n₂) : block_diagonal_sum A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [block_diagonal_sum]
@[simp] theorem block_diagonal_sum_lower_left (i : Fin m₂) (j : Fin n₁) : block_diagonal_sum A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [block_diagonal_sum]
@[simp] theorem block_diagonal_sum_nat_add (i : Fin m₂) (j : Fin n₂) : block_diagonal_sum A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [block_diagonal_sum]
end D

section h_arg_8482
variable {R : Type} [CommRing R] {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
theorem matrix_ext_blocks {M N : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R}
    (h1 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = N (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))
    (h2 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = N (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))
    (h3 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = N (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))
    (h4 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = N (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)) : M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem block_diagonal_mul (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (A' : Matrix (Fin n₁) (Fin p₁) R) (B' : Matrix (Fin n₂) (Fin p₂) R) :
    block_diagonal_sum A B * block_diagonal_sum A' B' = block_diagonal_sum (A * A') (B * B') := by
  apply matrix_ext_blocks <;> intro i j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem block_diagonal_sum_sub (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    block_diagonal_sum A B - block_diagonal_sum A' B' = block_diagonal_sum (A - A') (B - B') := by
  apply matrix_ext_blocks <;> intro i j <;> simp
theorem block_diagonal_sum_add (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    block_diagonal_sum A B + block_diagonal_sum A' B' = block_diagonal_sum (A + A') (B + B') := by
  apply matrix_ext_blocks <;> intro i j <;> simp
theorem neg_block_diagonal_sum (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    -block_diagonal_sum A B = block_diagonal_sum (-A) (-B) := by
  apply matrix_ext_blocks <;> intro i j <;> simp
theorem smul_block_diagonal_sum (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • block_diagonal_sum A B = block_diagonal_sum (c • A) (c • B) := by
  apply matrix_ext_blocks <;> intro i j <;> simp
theorem transpose_block_diagonal_sum (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (block_diagonal_sum A B)ᵀ = block_diagonal_sum Aᵀ Bᵀ := by
  apply matrix_ext_blocks <;> intro i j <;> simp
theorem block_diagonal_sum_one : (block_diagonal_sum (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R)) = 1 := by
  simp [block_diagonal_sum, fromBlocks_one]
theorem map_block_diagonal_sum {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (A : Matrix (Fin m₁) (Fin n₁) R)
    (B : Matrix (Fin m₂) (Fin n₂) R) : (block_diagonal_sum A B).map f = block_diagonal_sum (A.map f) (B.map f) := by
  apply matrix_ext_blocks <;> intro i j <;> simp [hf]
end h_arg_8482

section h_arg_3397
variable {K : Type} [Field K] {m₁ m₂ : ℕ}
theorem inv_block_diagonal_sum (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₂) (Fin m₂) K) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (block_diagonal_sum A B)⁻¹ = block_diagonal_sum A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [block_diagonal_mul, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, block_diagonal_sum_one]
end h_arg_3397

end is_admissible_matrix.LT.ComplexMatrices
