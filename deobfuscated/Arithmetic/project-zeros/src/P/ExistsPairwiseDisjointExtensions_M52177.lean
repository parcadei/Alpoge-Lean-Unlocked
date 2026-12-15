module

public import P.DistLeOfObservableFamilyClose_M80661
public import P.ExistsLipschitzRemainder_M12605

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem exists_pairwise_disjoint_extensions {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset prime_measure_index) (V : Finset prime_measure_index) :
    ∃ (g : σ → residue_coordinate_space) (J : σ → Finset prime_measure_index), (∀ i ∈ s, residue_index_sets_compatible (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, J, h_loc_14347, blo_104⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := exists_disjoint_translate (E a) (V ∪ s.biUnion J)
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hex, Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp hJ').1,
          (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).1⟩⟩
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hia]
        exact h_loc_14347 i hi
    · have key : ∀ j ∈ s, Disjoint J' (J j) := fun j hj =>
        ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).2).mono_right
          (Finset.subset_biUnion_of_mem J hj)
      intro i hi j hj hij
      by_cases hia : i = a <;> by_cases h_ne_28 : j = a
      · exact absurd (hia.trans h_ne_28.symm) hij
      · subst hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left h_ne_28
        simp only [Function.update_self, Function.update_of_ne h_ne_28]
        exact key j hj'
      · subst h_ne_28
        have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        simp only [Function.update_self, Function.update_of_ne hia]
        exact (key i hi').symm
      · have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left h_ne_28
        simp only [Function.update_of_ne hia, Function.update_of_ne h_ne_28]
        exact blo_104 i hi' j hj' hij

end com_125
