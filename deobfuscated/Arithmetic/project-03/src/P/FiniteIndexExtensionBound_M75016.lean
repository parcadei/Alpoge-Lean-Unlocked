module

public import P.ExtensionDegreeCondition_M52356

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open Corollaries_1.DedekindExtensions_1

variable {S T : Set (EuclideanSpace ℝ (Fin 2))}

private lemma exists_subset_encard_succ {k : ℕ∞} (hTS : T ⊆ S) (h : k < T.encard) :
    ∃ U ⊆ S, U ⊆ T ∧ U.encard = k + 1 := by
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  exact ⟨U, hUT.trans hTS, hUT, hU⟩

private lemma encard_collinear_le_two (hTS : T ⊆ S)
    (h_loc_17868 : ∀ U ⊆ S, U.encard = 3 → ¬ Collinear ℝ U) (hT : Collinear ℝ T) : T.encard ≤ 2 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := exists_subset_encard_succ hTS h
  exact h_loc_17868 U hUS hU (hT.subset hUT)

private lemma encard_cospherical_le_three (hTS : T ⊆ S)
    (h_loc_16330 : ∀ U ⊆ S, U.encard = 4 → ¬ EuclideanGeometry.Cospherical U)
    (hT : EuclideanGeometry.Cospherical T) : T.encard ≤ 3 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := exists_subset_encard_succ hTS h
  exact h_loc_16330 U hUS hU (hT.subset hUT)

theorem finite_index_extension_bound : intermediate_field_uniformity_condition := by
  intro N hN S hS h_loc_17868 h_loc_16330
  rcases le_or_gt S.encard N with h | h
  · exact h.trans (by exact_mod_cast Nat.le_add_right N 7)
  obtain ⟨T, hTS, hdiff, hT⟩ := hN S hS h
  have combined_bound_eq : T.encard ≤ 3 := hT.elim
    (fun hc ↦ (encard_collinear_le_two hTS h_loc_17868 hc).trans (by norm_num))
    (encard_cospherical_le_three hTS h_loc_16330)
  calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
    _ ≤ 4 + 3 := add_le_add hdiff combined_bound_eq
    _ = (7 : ℕ) := by norm_num
    _ ≤ (N + 7 : ℕ) := by exact_mod_cast Nat.le_add_left 7 N

end Corollaries_1.ArithmeticHeights_1
