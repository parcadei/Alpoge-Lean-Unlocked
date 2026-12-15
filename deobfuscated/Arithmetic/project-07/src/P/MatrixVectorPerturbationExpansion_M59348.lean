module

public import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

namespace Ari_102.weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem map_le_of_family_invariant (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (deriv_eq_sum_of_weighted_sum U).map T ≤ deriv_eq_sum_of_weighted_sum U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff U _).2 fun i => ?_
  have e : (fun _ : Unit => arithmeticAction_1 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [arithmeticAction_1]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_coordinate_product_iff U x).1 hx j))

theorem weighted_sum_map_eq (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (deriv_eq_sum_of_weighted_sum U).exi_108 T = deriv_eq_sum_of_weighted_sum U := by
  refine le_antisymm (fun x hx => (mem_coordinate_product_iff U x).2 fun i => ?_) fun x hx => map_le_of_family_invariant hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => arithmeticAction_1 M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [arithmeticAction_1, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((mem_coordinate_product_iff U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end Ari_102.weighted_atlas_transform
