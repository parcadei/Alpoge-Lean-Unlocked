module
public import P.NumberFieldPairHeight_M36319

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

theorem finite_field_data_condition_1 : exists_minimal_zero_subsum := by
  intro K _ k y hsum hy
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  let P : Finset (Fin k) → Prop := fun I => I.Nonempty ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0
  have h₀ : P (Finset.univ.filter fun i => y i ≠ 0) := by
    refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩,
      fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  obtain ⟨I, hI, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨h_loc_5459, h_loc_17582, h_loc_22080⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, h_loc_17582, h_loc_22080, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := h_loc_5459.card_pos; omega)
    rw [Finset.sum_singleton] at h_loc_22080
    exact h_loc_17582 i (Finset.mem_singleton_self i) h_loc_22080
  · intro J blo_104 h_loc_4412 h_mem_2535
    have hJP : P J := ⟨h_loc_4412, fun i hi => h_loc_17582 i (blo_104.subset hi), h_mem_2535⟩
    have h₁ := stable_subspace_of_commuting_span J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card blo_104
    omega

end w_arith.Roth_1.Subspace_1
