import P.GradedOperatorExpansion_M36065
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem intermediate_field_valuation_condition_holds_1 : intermediate_field_valuation_condition_48 := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R
  refine ⟨fun i => by rw [(h L S').1, (h L S).1, e.prime_matrix_condition_of_siegel_geometry, R.val], ?_, fun β hβ => ⟨?_, ?_⟩⟩
  · have h1 : (Finset.univ : Finset S'.ι) = Finset.univ.map e.ι ∪ E.image new := by
      ext i'
      simpa using R.all i'
    have h2 : Disjoint (Finset.univ.map e.ι) (E.image new) := by
      rw [Finset.disjoint_left]
      intro i' h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨β, hβ, h3⟩ := Finset.mem_image.mp h2
      exact (R.scaled_box_comparison β hβ).1 i h3.symm
    change Finset.univ.card = Finset.univ.card + _
    rw [h1, Finset.card_union_of_disjoint h2, Finset.card_map, Finset.card_image_of_injOn R.inj]
  · rw [(h L S').1, (R.scaled_box_comparison β hβ).2.1, (R.scaled_box_comparison β hβ).2.2]
    rfl
  · have n1 := (hE β hβ).1
    have ne : S'.adj_100 (e.up β) ≠ S'.adj_100 (e.up (S.adj_100 β)) := fun h =>
      S.mem_moved_set_iff_1.mp n1 (e.up.injective (S'.adjoint_relation_injective_1 h)).symm
    have h1 : ({S'.adj_100 (e.up β), S'.adj_100 (e.up (S.adj_100 β))} : Finset S'.monodromy_comparison_condition) = S'.filtration_data_of_injective_cast.filter fun γ => γ.1 = new β := by
      refine Finset.eq_of_subset_of_card_le (fun γ hγ => ?_) ?_
      · rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Finset.mem_filter.mpr ⟨S'.adjoint_mem_iff.mpr ((R.nodes β).mpr n1), (R.cut β hβ).1⟩
        · rw [Finset.mem_singleton.mp hγ]
          exact Finset.mem_filter.mpr
            ⟨S'.adjoint_mem_iff.mpr ((R.nodes _).mpr (S.adjoint_mem_iff.mpr n1)), (R.cut β hβ).2⟩
      · rw [Finset.card_pair ne]
        exact (R.scaled_box_comparison β hβ).2.2.le
    intro γ hγ
    have := Finset.ext_iff.mp h1 γ
    simpa [hγ] using this.symm

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
