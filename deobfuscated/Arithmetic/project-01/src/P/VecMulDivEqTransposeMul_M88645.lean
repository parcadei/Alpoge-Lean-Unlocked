import P.ValuativeMatrix_M72626

noncomputable section
namespace w_arith.FixedDegree_1
namespace block_matrix_transfer

variable {F : Type} [Field F] {s r : ℕ}

theorem weighted_transpose_mul_vec_injective (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (weighted_transpose x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, weighted_transpose, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem vec_mul_div_eq_transpose_mul (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (weighted_transpose x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, weighted_transpose, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end block_matrix_transfer

open block_matrix_transfer in
theorem block_matrix_transfer_holds : block_matrix_transfer := by
  intro stable_subspace_of_commuting_span F _ _ k s r x V Φ S J _ hx hV h_le_8086 hns
  obtain ⟨C, L, hC, hmono, noe_100, hsum, h_loc_17908⟩ := stable_subspace_of_commuting_span F (Fin s ⊕ Fin r) s (weighted_transpose x V) Φ S
    (weighted_transpose_mul_vec_injective x V hx hV) fun w => ⟨(h_le_8086 w).1, (h_le_8086 w).2.1, (h_le_8086 w).2.2.1⟩
  refine ⟨weighted_transpose x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, noe_100, hsum, h_loc_17908⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (h_le_8086 w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have h_loc_24996 : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (weighted_transpose x V * C) l a := funext (vec_mul_div_eq_transpose_mul x V C a)
    rw [h_loc_24996]
    exact (noe_100 l a).1 w
  · rw [vec_mul_div_eq_transpose_mul]
    exact ((noe_100 l a).2 w).trans (Real.exp_le_exp.mpr hle)

end w_arith.FixedDegree_1
