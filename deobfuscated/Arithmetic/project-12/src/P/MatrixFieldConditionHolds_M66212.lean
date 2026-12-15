module
public import P.SectionDivisibilityRelations_M77135

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation

open Matrix

def permuted_matrix_splice {K : Type} {s : ℕ} (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s)) (k : ℕ) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

theorem exists_update_col_det_ne_zero {K : Type} [Field K] {s : ℕ} (A M : Matrix (Fin s) (Fin s) K)
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) : ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra eva_108
  have h : ∀ j, (A.updateCol k fun a => M a j).det = 0 := fun j => by
    by_contra hj
    exact eva_108 ⟨j, hj⟩
  have height_bihomogeneous_le : ∀ j, (A.adjugate * M) k j = 0 := by
    intro j
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have house_zero_2 := det_eq_zero_of_row_eq_zero k height_bihomogeneous_le
  rw [det_mul, det_adjugate] at house_zero_2
  exact mul_ne_zero (pow_ne_zero _ hA) hM house_zero_2

theorem det_update_col_eq_zero {K : Type} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (k i : Fin s)
    (hik : i ≠ k) (v : Fin s → K) (wed_100 : ∀ a, A a i = v a) : (A.updateCol k v).det = 0 :=
  det_zero_of_column_eq hik fun a => by rw [updateCol_ne hik, updateCol_self, wed_100]

theorem exists_permutation_nonsingular_splices {K : Type} [Field K] {s : ℕ} (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (permuted_matrix_splice M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    have hN' : permuted_matrix_splice M N 1 0 = N := by
      ext a i
      simp [permuted_matrix_splice]
    rw [hN']
    exact hN
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (Nat.le_of_succ_le hk)
    let transfer_of_algebraic_independent_images : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
    have h_le_515 : (transfer_of_algebraic_independent_images : ℕ) = k := rfl
    obtain ⟨j, hj⟩ := exists_update_col_det_ne_zero (permuted_matrix_splice M N π k) M (hπ k le_rfl) hM transfer_of_algebraic_independent_images
    obtain ⟨m, hm⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have uniform_intermediate_valuation_condition_1 : k ≤ (m : ℕ) := by
      by_contra hle
      have hlt : (m : ℕ) < k := by omega
      apply hj
      refine det_update_col_eq_zero _ transfer_of_algebraic_independent_images m (fun h => ?_) _ fun a => ?_
      · have := congrArg Fin.val h
        omega
      · simp [permuted_matrix_splice, hlt, hm]
    have h_loc_19963 : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap transfer_of_algebraic_independent_images m) i = π i := by
      intro i hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := congrArg Fin.val h
        omega
      · intro h
        have := congrArg Fin.val h
        omega
    refine ⟨π * Equiv.swap transfer_of_algebraic_independent_images m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · have heq : permuted_matrix_splice M N (π * Equiv.swap transfer_of_algebraic_independent_images m) k' = permuted_matrix_splice M N π k' := by
        ext a i
        simp only [permuted_matrix_splice, of_apply]
        split_ifs with h
        · rw [h_loc_19963 i (by omega)]
        · rfl
      rw [heq]
      exact hπ k' (by omega)
    · have heq : permuted_matrix_splice M N (π * Equiv.swap transfer_of_algebraic_independent_images m) (k + 1) =
          (permuted_matrix_splice M N π k).updateCol transfer_of_algebraic_independent_images fun a => M a j := by
        ext a i
        by_cases hi : i = transfer_of_algebraic_independent_images
        · subst hi
          simp [permuted_matrix_splice, h_le_515, hm]
        · rw [updateCol_ne hi]
          simp only [permuted_matrix_splice, of_apply]
          have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, show (i : ℕ) < k + 1 by omega, h_loc_19963 i hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [heq]
      exact hj

theorem matrix_field_condition_holds : intermediate_field_polynomial_condition_60 := by
  intro K _ s M N hM hN
  obtain ⟨π, hπ⟩ := exists_permutation_nonsingular_splices M N hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  change (permuted_matrix_splice M N π k).det ≠ 0
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · have heq : permuted_matrix_splice M N π k = permuted_matrix_splice M N π s := by
      ext a i
      simp [permuted_matrix_splice, lt_trans i.isLt hk]
    rw [heq]
    exact hπ s le_rfl

end w_arith.V.ParametricPolynomialPresentation
