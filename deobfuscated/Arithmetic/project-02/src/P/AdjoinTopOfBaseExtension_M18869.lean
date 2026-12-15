import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace IntermediateFieldInt_1

theorem adjoin_top_of_base_extension {F L : Type} [Field F] [Field L] [Algebra F L] (M : IntermediateField F L)
    (S : Set L) (h : IntermediateField.adjoin F S = ⊤) : IntermediateField.adjoin M S = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin F S := h ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin F S ≤ (IntermediateField.adjoin M S).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin M S hs
  exact hle hy

end IntermediateFieldInt_1

theorem intermediate_field_integer_condition_3 : comparison_condition_5 := by
  intro _ h_loc_12608 h_loc_22492 lattice_period_condition_holds 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hcomm x n r b hk hb f hf
  obtain ⟨M', hM', hadj⟩ := h_loc_12608 𝒰 E L K Ω e ℓ he hℓ hcomm
    (fun k => IntermediateField.adjoin (E k) {x k}) n r b
    fun k => ⟨(hk k).2.1, (hk k).2.2.1, IntermediateFieldInt_1.adjoin_top_of_base_extension _ _ (hk k).2.2.2⟩
  have hR := h_loc_22492 𝒰 E L K Ω e ℓ he hℓ hcomm x fun k => (hk k).1
  refine lattice_period_condition_holds K Ω (IntermediateField.adjoin K {ℓ x}) M' r (fun i => ℓ (b i)) ?_ ?_ hb hadj f hf
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact (hM' _).2 ⟨x, rfl, fun k => IntermediateField.mem_adjoin_simple_self _ _⟩
  · intro g hg halg
    obtain ⟨w, rfl, hw⟩ := (hM' g).1 hg
    exact hR.2 w hw halg

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
