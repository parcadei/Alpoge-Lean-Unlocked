import P.Core_M96112

namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 Matrix

variable {g : ℕ}

noncomputable def upper_triangular_entry (Z : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangular_indices g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def symmetric_square_matrix_1 (A : Matrix (Fin g) (Fin g) ℂ) : Matrix (upper_triangular_indices g) (upper_triangular_indices g) ℂ :=
  of fun q p => upper_triangular_entry (A * upper_triangular_basis_matrix p * Aᵀ) q

theorem upper_triangular_basis_is_symm (p : upper_triangular_indices g) : (upper_triangular_basis_matrix p).IsSymm := by
  simp [upper_triangular_basis_matrix, Matrix.IsSymm, add_comm]

theorem upper_triangular_basis_entry (p q : upper_triangular_indices g) :
    upper_triangular_entry (upper_triangular_basis_matrix p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [upper_triangular_entry, upper_triangular_basis_matrix, Matrix.add_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

theorem sum_upper_triangular_basis_eq_self {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, upper_triangular_entry Z p • upper_triangular_basis_matrix p = Z := by
  have key : ∀ q : upper_triangular_indices g, (∑ p, upper_triangular_entry Z p • upper_triangular_basis_matrix p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, upper_triangular_entry Z p * upper_triangular_entry (upper_triangular_basis_matrix p) q = upper_triangular_entry Z q
      simp [upper_triangular_basis_entry]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (upper_triangular_entry Z p * ·) ((upper_triangular_basis_is_symm p).apply j i)

theorem sum_basis_eq_congruence (A : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangular_indices g) :
    ∑ q, symmetric_square_matrix_1 A q p • upper_triangular_basis_matrix q = A * upper_triangular_basis_matrix p * Aᵀ :=
  sum_upper_triangular_basis_eq_self (by simp [Matrix.IsSymm, (upper_triangular_basis_is_symm p).eq, Matrix.mul_assoc])

theorem symmetric_square_mul (A B : Matrix (Fin g) (Fin g) ℂ) :
    symmetric_square_matrix_1 (A * B) = symmetric_square_matrix_1 A * symmetric_square_matrix_1 B := by
  ext q p
  have : A * B * upper_triangular_basis_matrix p * (A * B)ᵀ = A * (B * upper_triangular_basis_matrix p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [symmetric_square_matrix_1, of_apply, this, ← sum_basis_eq_congruence, Matrix.mul_sum, Matrix.sum_mul, upper_triangular_entry,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

theorem symmetric_square_diagonal (d : Fin g → ℂ) :
    symmetric_square_matrix_1 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : symmetric_square_matrix_1 (diagonal d) q p = d q.1.1 * d q.1.2 * upper_triangular_entry (upper_triangular_basis_matrix p) q := by
    simp only [symmetric_square_matrix_1, of_apply, upper_triangular_entry, diagonal_transpose, mul_diagonal, diagonal_mul]
    ring
  simp [this, upper_triangular_basis_entry, diagonal_apply, eq_comm]

theorem prod_upper_triangular_eq_pow (d : Fin g → ℂ) : ∏ p : upper_triangular_indices g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) : ∏ p : upper_triangular_indices g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) : ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem det_symmetric_square_1 (A : Matrix (Fin g) (Fin g) ℂ) : (symmetric_square_matrix_1 A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (symmetric_square_matrix_1 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [symmetric_square_diagonal, det_diagonal, det_diagonal, prod_upper_triangular_eq_pow]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (symmetric_square_matrix_1 (A * B)).det = (symmetric_square_matrix_1 A).det * (symmetric_square_matrix_1 B).det := by
    rw [symmetric_square_mul, det_mul]
  refine diagonal_transvection_induction (fun A => (symmetric_square_matrix_1 A).det = A.det ^ (g + 1)) A (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply, single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one, hd] at h₁
  have h₂ : (symmetric_square_matrix_1 (transvection i j c)).det ≠ 0 := left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (symmetric_square_matrix_1 (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (symmetric_square_matrix_1 A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_upper_triangular_indices_3 (g : ℕ) : Fintype.card (upper_triangular_indices g) = g * (g + 1) / 2 := by
  have h := prod_upper_triangular_eq_pow (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (upper_triangular_indices g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

theorem upper_triangular_basis_quadratic_form (u : Fin g → ℂ) (p : upper_triangular_indices g) :
    u ⬝ᵥ upper_triangular_basis_matrix p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [upper_triangular_basis_matrix, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem exists_symmetric_square_matrix (A : Matrix (Fin g) (Fin g) ℂ) : ∃ B : Matrix (upper_triangular_indices g) (upper_triangular_indices g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : upper_triangular_indices g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : upper_triangular_indices g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_symmetric_square_1 A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← upper_triangular_basis_quadratic_form, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    ← sum_basis_eq_congruence, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, upper_triangular_basis_quadratic_form, smul_eq_mul]
  ring

end NumberFieldEmbeddings_1
