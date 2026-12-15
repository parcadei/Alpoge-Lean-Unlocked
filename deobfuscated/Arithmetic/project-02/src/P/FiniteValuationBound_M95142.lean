import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem finite_valuation_bound_7 : residual_place_condition := by
  intro K h_loc_21030 hD h_loc_1176 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS
  have conn := h_loc_21030 L Ω F t hB hg X b S M hM
  have deg := K.degree L Ω F t hB X b S M hM.pre
  have d1 := (K.skel L S).1
  have all : ∀ s : Set S.ι, s.Nonempty → (∀ β ∈ S.filtration_data_of_injective_cast, β.1 ∈ s → (S.adj_100 β).1 ∈ s) → (∀ i ∈ s, S.d i ≤ 0) →
      False := by
    intro s h1 h2 h3
    have := conn s h1 fun β hβ => by
      by_cases h : β ∈ S.filtration_data_of_injective_cast
      · exact h2 β h hβ
      · rwa [S.not_mem_iff_fixed.mp h]
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h3 i (this ▸ Set.mem_univ i)
    omega
  have tail : ∀ i, S.d i = -1 → prime_matrix_condition_of_siegel_geometry L (S.K i) = 0 ∧ S.val i = 1 := fun i h => by
    have := d1 i
    omega
  have one : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ γ ∈ S.filtration_data_of_injective_cast, γ.1 = β.1 → S.d β.1 = -1 → γ = β := fun β hβ γ hγ h h' =>
    Finset.card_le_one.mp (tail _ h').2.le _ (Finset.mem_filter.mpr ⟨hγ, h⟩) _ (Finset.mem_filter.mpr ⟨hβ, rfl⟩)
  obtain ⟨i, hi⟩ : ∃ i, S.d i = -1 := by
    obtain ⟨i, hi⟩ := not_forall.mp hS
    have h1 := d1 i
    have h2 : S.val i ≠ 0 := fun h => all {i} ⟨i, rfl⟩
      (fun β hβ h' => (Finset.notMem_empty β (Finset.card_eq_zero.mp h ▸ Finset.mem_filter.mpr ⟨hβ, h'⟩)).elim)
      (by
        rintro _ rfl
        omega)
    exact ⟨i, by omega⟩
  have hL : S.LowValenceSubset {i | S.d i = -1} := by
    refine ⟨fun i h => ⟨(tail i h).1, .inl (tail i h).2⟩, fun β hβ h1 h2 => ?_, fun β hβ h hf => (hf ?_).elim⟩
    · refine all {β.1, (S.adj_100 β).1} ⟨_, .inl rfl⟩ ?_ ?_
      · rintro γ hγ (h | h)
        · exact one β hβ γ hγ h h1 ▸ .inr rfl
        · rw [one _ (S.adjoint_mem_iff.mpr hβ) γ hγ h h2, S.pointwise_refl_eq_1]
          exact .inl rfl
      · rintro _ (rfl | rfl)
        exacts [h1.trans_le (by norm_num), h2.trans_le (by norm_num)]
    · unfold FiniteFieldFamily.nonproportional_of_distinct_unit_residues
      split_ifs with h'
      · obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := h'
        exact (g2 (S.adjoint_relation_injective_1 (one _ (S.adjoint_mem_iff.mpr hβ) _ (S.adjoint_mem_iff.mpr g1) lift_compatibility_of_intertwining h))).elim
      · rfl
  obtain ⟨S', M', e, h', p1, p2, -⟩ := hD L Ω F t hB X b S M hM.pre _ hL
  refine ⟨S', M', h', ?_, fun j hj h i' => ?_⟩
  · have := (Set.ncard_pos (s := {i | S.d i = -1})).mpr ⟨i, hi⟩
    omega
  · obtain ⟨π, -, h1, -⟩ := h_loc_1176 L Ω F t hB X b S M hM.pre j hj h
    obtain ⟨k, hk⟩ := (p1 (π (e.ι i'))).mp fun h => (p1 _).mpr ⟨i', rfl⟩ ((h1 _).1.symm.trans h)
    exact ⟨k, fun f => by rw [← e.v, ← e.v, hk, (h1 _).2]⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
