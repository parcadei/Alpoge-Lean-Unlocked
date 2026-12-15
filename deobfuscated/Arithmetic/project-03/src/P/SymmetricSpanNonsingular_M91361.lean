module
public import P.GrowthDualityHypotheses_M86291
public import P.SumSkewEqUpperTriangle_M68430

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open Matrix w_arith.AbelianHeights_1.GradedOperatorExpansion.symmetric_span_nonsingularity

public theorem symmetric_span_nonsingular : symmetric_span_nonsingularity := by
  intro F τ _ _ _ k B hB exists_det_difference_representation
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  letI : LinearOrder τ := LinearOrder.lift' (Finite.equivFin τ) (Finite.equivFin τ).injective
  haveI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨A, h_le_13, h_arg_1087⟩ : ∃ A ∈ Submodule.span F (Set.range B),
      ∀ A' ∈ Submodule.span F (Set.range B), A'.rank ≤ A.rank := by
    obtain ⟨A, hA, hr⟩ := Nat.findGreatest_spec (P := fun r => ∃ A ∈ Submodule.span F (Set.range B),
      A.rank = r) (Nat.zero_le k) ⟨0, zero_mem _, Matrix.rank_zero⟩
    refine ⟨A, hA, fun A' hA' => ?_⟩
    rw [hr]
    exact Nat.le_findGreatest (A'.rank_le_width) ⟨A', hA', rfl⟩
  obtain ⟨P, Q, hPQ, a, h_loc_6093⟩ := exists_diagonal_congruence_of_is_symm (is_symm_of_mem_span hB h_le_13)
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have h_loc_12252 : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  let B' : τ → Matrix (Fin k) (Fin k) F := fun t => Pᵀ * B t * P
  have hB' : ∀ t, (B' t).IsSymm := fun t => by
    unfold Matrix.IsSymm
    simp only [B', transpose_mul, transpose_transpose, (hB t).eq, Matrix.mul_assoc]
  have h_loc_19213 : ∀ x, (∀ t, B' t *ᵥ x = 0) → x = 0 := by
    intro x hx
    have h1 : P *ᵥ x = 0 := exists_det_difference_representation _ fun t => by
      have := congrArg (Qᵀ *ᵥ ·) (hx t)
      simpa [B', mulVec_mulVec, ← Matrix.mul_assoc, h_loc_12252] using this
    rw [show x = Q *ᵥ (P *ᵥ x) by rw [mulVec_mulVec, hQP, one_mulVec], h1, mulVec_zero]
  have hdiag : diagonal a ∈ Submodule.span F (Set.range B') := by
    rw [← h_loc_6093]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h_le_13
    rw [← hc]
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, ?_⟩
    simp only [B', Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have h_loc_23027 : IsUnit P.det := by
    have := congrArg det hPQ
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  have h_loc_14149 : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hr : ∀ X : Matrix (Fin k) (Fin k) F, (Pᵀ * X * P).rank = X.rank := fun X => by
    rw [rank_mul_eq_left_of_isUnit_det P _ h_loc_23027, rank_mul_eq_right_of_isUnit_det Pᵀ X h_loc_14149]
  have hrank : ∀ t (s : F), (diagonal a + s • B' t).rank ≤ (diagonal a).rank := by
    intro t s
    have e : diagonal a + s • B' t = Pᵀ * (A + s • B t) * P := by
      rw [← h_loc_6093]
      simp only [B', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, ← h_loc_6093, hr, hr]
    exact h_arg_1087 _ (add_mem h_le_13 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)))
  have int_109 : ∀ t i i', a i = 0 → a i' = 0 → B' t i i' = 0 := fun t i i' hi hi' =>
    entry_eq_zero_of_rank_bound a (B' t) (hrank t) hi hi'
  obtain ⟨N, hN, dif_105⟩ := exists_symmetric_matrix_combination B' a hB' h_loc_19213 hdiag int_109
  refine ⟨Qᵀ * N * Q, congruence_mem_of_right_inverse B hPQ hN, ?_⟩
  have h_ne_zero_250 : Q.det ≠ 0 := by
    intro h
    have := congrArg det hPQ
    rw [det_mul, det_one, h, mul_zero] at this
    exact zero_ne_one this
  rw [det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero h_ne_zero_250 dif_105) h_ne_zero_250

end w_arith.AbelianHeights_1.GradedOperatorExpansion
