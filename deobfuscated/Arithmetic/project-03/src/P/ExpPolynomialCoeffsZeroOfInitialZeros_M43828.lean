module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1
open Polynomial

variable {F : Type} [Field F]

private noncomputable def affine_polynomial_transform (b a : F) (P : F[X]) : F[X] :=
  C b * P.comp (X + C 1) - C a * P

private theorem exp_poly_sum_shift_sub {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (a : F)
    (k : ℕ) :
    expPolySum_1 α (fun i => affine_polynomial_transform (α i) a (P i)) k =
      expPolySum_1 α P (k + 1) - a * expPolySum_1 α P k := by
  unfold expPolySum_1 affine_polynomial_transform
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add,
    Nat.cast_one, pow_succ]
  ring

private theorem nat_degree_transform_le_1 (b a : F) (P : F[X]) :
    (affine_polynomial_transform b a P).natDegree ≤ P.natDegree := by
  unfold affine_polynomial_transform
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_)
    (natDegree_C_mul_le _ _))
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private theorem translate_top_coeff_eq_leading_coeff (P : F[X]) :
    (P.comp (X + C 1)).coeff P.natDegree = P.leadingCoeff := by
  have h : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rw [← h, coeff_natDegree, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
    leadingCoeff_X_add_C, one_pow, mul_one]

private theorem eq_zero_of_twisted_difference_eq_zero {b a : F} (hba : b ≠ a) {P : F[X]}
    (h : affine_polynomial_transform b a P = 0) : P = 0 := by
  have hc := congrArg (fun Q => Q.coeff P.natDegree) h
  simp only [affine_polynomial_transform, coeff_sub, coeff_C_mul, translate_top_coeff_eq_leading_coeff,
    coeff_natDegree, coeff_zero] at hc
  have : (b - a) * P.leadingCoeff = 0 := by rw [sub_mul]; exact hc
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hba
  · exact leadingCoeff_eq_zero.mp h1

private theorem difference_constant_eq_zero (a : F) {P : F[X]}
    (hP : P.natDegree = 0) : affine_polynomial_transform a a P = 0 := by
  rw [eq_C_of_natDegree_eq_zero hP]
  simp [affine_polynomial_transform]

private theorem nat_degree_difference_lt (a : F) {P : F[X]} (hP : 0 < P.natDegree) :
    (affine_polynomial_transform a a P).natDegree < P.natDegree := by
  have exists_weighted_homogeneous_monic_relation : (P.comp (X + C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hR : P.comp (X + C 1) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at exists_weighted_homogeneous_monic_relation
    omega
  have hlt : (P.comp (X + C 1) - P).natDegree < P.natDegree := by
    by_cases h0 : P.comp (X + C 1) - P = 0
    · rw [h0, natDegree_zero]
      exact hP
    · refine natDegree_lt_natDegree h0 ?_
      have hd : (P.comp (X + C 1)).degree = P.degree := by
        rw [degree_eq_natDegree hR, degree_eq_natDegree (ne_zero_of_natDegree_gt hP), exists_weighted_homogeneous_monic_relation]
      have hl : (P.comp (X + C 1)).leadingCoeff = P.leadingCoeff := by
        rw [leadingCoeff, exists_weighted_homogeneous_monic_relation, translate_top_coeff_eq_leading_coeff]
      exact hd ▸ degree_sub_lt_left hd hR hl
  have : affine_polynomial_transform a a P = C a * (P.comp (X + C 1) - P) := by
    unfold affine_polynomial_transform
    ring
  rw [this]
  exact (natDegree_C_mul_le _ _).trans_lt hlt

private theorem nat_degree_eq_zero_of_shift_invariant [CharZero F] {P : F[X]}
    (h : P.comp (X + C 1) = P) : P.natDegree = 0 := by
  have com_102 : ∀ k : ℕ, P.eval (k : F) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := congrArg (eval (k : F)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at hk
      rw [Nat.cast_succ, hk, ih]
  have house_zero_2 : P - C (P.eval 0) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := F))).mono ?_)
    rintro x ⟨k, rfl⟩
    simp [com_102 k]
  rw [sub_eq_zero.mp house_zero_2, natDegree_C]

private theorem exp_poly_vanishing_implies_zero [CharZero F] (N : ℕ) :
    ∀ (n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
      Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
      (∀ k < N, expPolySum_1 α P k = 0) → ∀ i, P i = 0 := by
  induction N with
  | zero =>
    intro n α P _ _ hsum _ i
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ N ih =>
    intro n α P hα hα0 hsum h_mem_816
    rcases n with _ | m
    · exact fun i => i.elim0
    set a := α (Fin.last m) with ha
    set Q : Fin (m + 1) → F[X] := fun i => affine_polynomial_transform (α i) a (P i) with h_loc_22225
    have h_lt_570 : ∀ k < N, expPolySum_1 α Q k = 0 := by
      intro k hk
      rw [h_loc_22225, exp_poly_sum_shift_sub, h_mem_816 (k + 1) (by omega), h_mem_816 k (by omega), mul_zero,
        sub_zero]
    have eva_108 : ∀ i : Fin m, Q (Fin.castSucc i) = 0 → P (Fin.castSucc i) = 0 := by
      intro i hi
      refine eq_zero_of_twisted_difference_eq_zero (fun h => ?_) hi
      exact (Fin.castSucc_lt_last i).ne (hα h)
    rw [Fin.sum_univ_castSucc] at hsum
    by_cases hd : (P (Fin.last m)).natDegree = 0
    · have h_loc_9897 : Q (Fin.last m) = 0 := difference_constant_eq_zero a hd
      have hsum' : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤ N := by
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (nat_degree_transform_le_1 _ _ _) 1
        omega
      have h_loc_22756 : ∀ k < N, expPolySum_1 (α ∘ Fin.castSucc) (Q ∘ Fin.castSucc) k = 0 := by
        intro k hk
        rw [← h_lt_570 k hk]
        simp only [expPolySum_1, Function.comp_apply]
        rw [Fin.sum_univ_castSucc (n := m), h_loc_9897, eval_zero, zero_mul, add_zero]
      have hcs : ∀ i : Fin m, P (Fin.castSucc i) = 0 := fun i =>
        eva_108 i (ih m _ _ (hα.comp (Fin.castSucc_injective m)) (fun i => hα0 _) hsum' h_loc_22756 i)
      have h0 := h_mem_816 0 (Nat.succ_pos N)
      simp only [expPolySum_1] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [hcs, eval_zero, Finset.sum_const_zero, zero_add, pow_zero,
        mul_one, Nat.cast_zero] at h0
      have hlast : P (Fin.last m) = 0 := by
        rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_eq_eval_zero, h0, map_zero]
      intro i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact hcs i
    · exfalso
      have h_loc_17890 : ∑ i, ((Q i).natDegree + 1) ≤ N := by
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin m, ((Q (Fin.castSucc i)).natDegree + 1) ≤
            ∑ i : Fin m, ((P (Fin.castSucc i)).natDegree + 1) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add_right (nat_degree_transform_le_1 _ _ _) 1
        have h2 : (Q (Fin.last m)).natDegree < (P (Fin.last m)).natDegree :=
          nat_degree_difference_lt a (Nat.pos_of_ne_zero hd)
        omega
      have h_ne_zero_368 := ih (m + 1) α Q hα hα0 h_loc_17890 h_lt_570 (Fin.last m)
      have hfix : (P (Fin.last m)).comp (X + C 1) = P (Fin.last m) := by
        have : C a * ((P (Fin.last m)).comp (X + C 1) - P (Fin.last m)) = 0 := by
          rw [← h_ne_zero_368, h_loc_22225]
          simp only [affine_polynomial_transform]
          ring
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (C_eq_zero.mp h1) (hα0 _)
        · exact sub_eq_zero.mp h1
      exact hd (nat_degree_eq_zero_of_shift_invariant hfix)

theorem exp_polynomial_coeffs_zero_of_initial_zeros : skolem_zero_problem := by
  intro F _ _ N n α P hα hα0 hsum h_mem_816
  exact exp_poly_vanishing_implies_zero N n α P hα hα0 hsum h_mem_816

end w_arith.Roth_1.Subspace_1
