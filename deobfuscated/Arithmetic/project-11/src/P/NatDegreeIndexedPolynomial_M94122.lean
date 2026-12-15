import P.ExistsConjugateCompanionOfTraceZero_M97494

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Polynomial

variable {R : Type} [CommRing R]

private def extended_coefficient {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def indexed_polynomial_of_coefficients {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (extended_coefficient a i))

private theorem indexed_polynomial_succ {n : ℕ} (a : Fin n → R) (k : ℕ) :
    indexed_polynomial_of_coefficients a (k + 1) = indexed_polynomial_of_coefficients a k * (X - C (extended_coefficient a k)) :=
  Finset.prod_range_succ _ _

private theorem indexed_polynomial_monic {n : ℕ} (a : Fin n → R) (k : ℕ) : (indexed_polynomial_of_coefficients a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem nat_degree_indexed_polynomial [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (indexed_polynomial_of_coefficients a k).natDegree = k := by
  rw [indexed_polynomial_of_coefficients, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem indexed_polynomial_eq_prod {n : ℕ} (a : Fin n → R) : indexed_polynomial_of_coefficients a n = ∏ i,
    (X - C (a i)) := by
  rw [indexed_polynomial_of_coefficients, ← Fin.prod_univ_eq_prod_range]
  simp [extended_coefficient]

private def indexed_polynomial_coeff_matrix {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (indexed_polynomial_of_coefficients a k).coeff i

private def matrix_of_coeffs {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem is_unit_coefficient_matrix [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (indexed_polynomial_coeff_matrix a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => indexed_polynomial_of_coefficients a k)
    fun k => (nat_degree_indexed_polynomial a k).le
  rw [Matrix.isUnit_iff_isUnit_det, indexed_polynomial_coeff_matrix, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (indexed_polynomial_of_coefficients a k).coeff k = 1 := fun k => by
    have := (indexed_polynomial_monic a k).coeff_natDegree
    rwa [nat_degree_indexed_polynomial] at this
  simp [hd]

private theorem companion_mul_coeff {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, exists_conjugate_companion_of_trace_zero n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [exists_conjugate_companion_of_trace_zero, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have eva_108 : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [eva_108, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem companion_intertwines_coefficient_matrix [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    exists_conjugate_companion_of_trace_zero n (∏ i, (X - C (a i))) * indexed_polynomial_coeff_matrix a = indexed_polynomial_coeff_matrix a * matrix_of_coeffs a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [indexed_polynomial_coeff_matrix, Matrix.of_apply]
  rw [companion_mul_coeff]
  have hsplit : ∀ j : Fin n, (indexed_polynomial_of_coefficients a j).coeff i * matrix_of_coeffs a j k =
      (if j = k then (indexed_polynomial_of_coefficients a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (indexed_polynomial_of_coefficients a j).coeff i else 0) := fun j => by
    simp only [matrix_of_coeffs, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : extended_coefficient a k = a k := by simp [extended_coefficient]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (indexed_polynomial_succ a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← indexed_polynomial_eq_prod, mul_comm (indexed_polynomial_of_coefficients a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (indexed_polynomial_of_coefficients a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_indexed_polynomial]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (indexed_polynomial_of_coefficients a k).coeff    (n - 1) = 1 := by
      have := (indexed_polynomial_monic a k).coeff_natDegree
      rw [nat_degree_indexed_polynomial] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (indexed_polynomial_of_coefficients a) hn, hsucc]; ring

private theorem lower_triangular_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_lower_triangular_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [lower_triangular_mul_diag ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aeval_intertwines_1 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem charpoly_aeval_companion_of_prod_linear : absolute_value_polynomial_condition_1 := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := is_unit_coefficient_matrix a
  have hL : (matrix_of_coeffs a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have h_lt_250 : j < k := hjk
    have h1 : j ≠ k := h_lt_250.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := h_lt_250; omega
    simp [matrix_of_coeffs, h1, h2]
  have hconj : aeval (exists_conjugate_companion_of_trace_zero n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrix_of_coeffs a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aeval_intertwines_1 (companion_intertwines_coefficient_matrix a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrix_of_coeffs a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_lower_triangular_diagonal hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_lower_triangular_diagonal hL h).2]
  simp [matrix_of_coeffs]

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
