module

public import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

namespace Ari_102.weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem matrix_vector_perturbation_expansion (x : Fin n → M.W) (i : Fin n) :
    (fun _ : Unit => arithmeticAction_1 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
  ext; simp [binary_map_apply_eq_sum, Finset.sum_apply]

theorem map_le_of_family_invariant (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (deriv_eq_sum_of_weighted_sum U).map T ≤ deriv_eq_sum_of_weighted_sum U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff U _).2 fun i => ?_
  rw [matrix_vector_perturbation_expansion]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact Submodule.smul_mem _ _ (hU hj ((mem_coordinate_product_iff U x).1 hx j))
  · rw [hT i j hj, zero_smul]; exact Submodule.zero_mem _

theorem weighted_sum_map_eq (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (deriv_eq_sum_of_weighted_sum U).exi_108 T = deriv_eq_sum_of_weighted_sum U := by
  refine le_antisymm (fun x hx => (mem_coordinate_product_iff U x).2 fun i => ?_)
    fun x hx => map_le_of_family_invariant hU hT ⟨x, hx, rfl⟩
  have hy := (mem_coordinate_product_iff U _).1 hx
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi := hy i
    rw [matrix_vector_perturbation_expansion, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hr : ∑ j ∈ Finset.univ.erase i, T i j • (fun _ : Unit => x j) ∈ (U i).1 := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
      · rw [hT i j h, zero_smul]; exact Submodule.zero_mem _
    have hs := (Submodule.add_mem_iff_left _ hr).1 hi
    simpa [smul_smul, hd i] using Submodule.smul_mem _ (T i i)⁻¹ hs

end Ari_102.weighted_atlas_transform
