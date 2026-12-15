import Mathlib
import R.SchemeResolutionProperty_M25534
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.IsIrreducibleOfMemStratumComponents_M24460
import R.FinsetIndicesImageStrictMono_M65158
import R.EventuallySiegelFamilyEstimate_M47355
import R.SchemeOverField_M99152

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace BlowupSequence

structure IdealSheafListMatching {Y : Scheme.{u}} (L L' : List Y.IdealSheafData) where
  size : ℕ
  index_map_2 : Fin size → Fin L.length
  list_index : Fin size → Fin L'.length
  strict_mono_index_1 : StrictMono index_map_2
  strict_mono_index : StrictMono list_index
  get_eq : ∀ a : Fin size, L.get (index_map_2 a) = L'.get (list_index a)
  exists_index_of_ne_top : ∀ i : Fin L.length, L.get i ≠ ⊤ → ∃ a : Fin size, index_map_2 a = i
  covers_non_top_indices : ∀ i : Fin L'.length, L'.get i ≠ ⊤ → ∃ a : Fin size, list_index a = i

namespace IdealSheafListMatching

def symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafListMatching L L') :
    IdealSheafListMatching L' L where
  size := h.size
  index_map_2 := h.list_index
  list_index := h.index_map_2
  strict_mono_index_1 := h.strict_mono_index
  strict_mono_index := h.strict_mono_index_1
  get_eq := fun a => (h.get_eq a).symm
  exists_index_of_ne_top := h.covers_non_top_indices
  covers_non_top_indices := h.exists_index_of_ne_top

def torus_approximation_of_linear_maps {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafListMatching L L')
    (J : Finset (Fin L.length)) : Finset (Fin h.size) :=
  Finset.filter (fun a => h.index_map_2 a ∈ J) Finset.univ

def eventually_siegel_family_estimate {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafListMatching L L')
    (J : Finset (Fin L.length)) : Finset (Fin L'.length) :=
  Finset.image h.list_index (h.torus_approximation_of_linear_maps J)

theorem mem_boundary_preimage_iff {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafListMatching L L')
    (J : Finset (Fin L.length)) (a : Fin h.size) :
    a ∈ h.torus_approximation_of_linear_maps J ↔ h.index_map_2 a ∈ J := by
  constructor
  · intro ha
    exact (Finset.mem_filter.1 ha).2
  · intro ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩

theorem mem_transported_indices_iff {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafListMatching L L')
    (J : Finset (Fin L.length)) (i : Fin L'.length) :
    i ∈ h.eventually_siegel_family_estimate J ↔ ∃ a : Fin h.size, h.list_index a = i ∧ h.index_map_2 a ∈ J := by
  constructor
  · intro hi
    rcases Finset.mem_image.1 hi with ⟨a, ha, hai⟩
    exact ⟨a, hai, (h.mem_boundary_preimage_iff J a).1 ha⟩
  · rintro ⟨a, hai, haJ⟩
    exact Finset.mem_image.2 ⟨a, (h.mem_boundary_preimage_iff J a).2 haJ, hai⟩

theorem ideal_sheaf_matching_symm_symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafListMatching L L') :
    h.symm.symm = h := rfl

end IdealSheafListMatching

private def ideal_matching_refl {Y : Scheme.{u}} (L : List Y.IdealSheafData) : IdealSheafListMatching L L where
  size := L.length
  index_map_2 := id
  list_index := id
  strict_mono_index_1 := strictMono_id
  strict_mono_index := strictMono_id
  get_eq := fun _ => rfl
  exists_index_of_ne_top := fun i _ => ⟨i, rfl⟩
  covers_non_top_indices := fun i _ => ⟨i, rfl⟩

private def ideal_matching_cons_top_left {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') : IdealSheafListMatching ((⊤ : Y.IdealSheafData) :: L) L' where
  size := rel.size
  index_map_2 := fun a => (rel.index_map_2 a).succ
  list_index := rel.list_index
  strict_mono_index_1 := fun a b hab => Fin.succ_lt_succ_iff.2 (rel.strict_mono_index_1 hab)
  strict_mono_index := rel.strict_mono_index
  get_eq := fun a => rel.get_eq a
  exists_index_of_ne_top := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      exact absurd rfl h0
    · intro j hj
      obtain ⟨a, ha⟩ := rel.exists_index_of_ne_top j hj
      exact ⟨a, by rw [ha]⟩
  covers_non_top_indices := rel.covers_non_top_indices

private def ideal_matching_cons_top_right {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') : IdealSheafListMatching L ((⊤ : Y.IdealSheafData) :: L') :=
  (ideal_matching_cons_top_left rel.symm).symm

private def matching_cons {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (D : Y.IdealSheafData)
    (rel : IdealSheafListMatching L L') : IdealSheafListMatching (D :: L) (D :: L') where
  size := rel.size + 1
  index_map_2 := Fin.cases 0 (fun b => (rel.index_map_2 b).succ)
  list_index := Fin.cases 0 (fun b => (rel.list_index b).succ)
  strict_mono_index_1 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.strict_mono_index_1 (Fin.succ_lt_succ_iff.1 hab))
  strict_mono_index := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.strict_mono_index (Fin.succ_lt_succ_iff.1 hab))
  get_eq := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rfl
    · simp only [Fin.cases_succ]
      exact rel.get_eq a'
  exists_index_of_ne_top := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.exists_index_of_ne_top j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]
  covers_non_top_indices := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.covers_non_top_indices j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]

private theorem matching_of_transform_eq {Y : Scheme.{u}} (n : ℕ) :
    ∀ L L' : List Y.IdealSheafData, L.length + L'.length ≤ n →
      SchemeOverField.transform_ideal_sheaves L = SchemeOverField.transform_ideal_sheaves L' →
      Nonempty (IdealSheafListMatching L L') := by
  induction n with
  | zero =>
      intro L L' hlen _
      cases L with
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega
      | nil =>
          cases L' with
          | cons _ _ =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          | nil => exact ⟨ideal_matching_refl []⟩
  | succ n ih =>
      intro L L' hlen h_loc_2669
      cases L with
      | nil =>
          cases L' with
          | nil => exact ⟨ideal_matching_refl []⟩
          | cons D' t' =>
              by_cases hD' : D' = ⊤
              · subst hD'
                have hlen' : ([] : List Y.IdealSheafData).length + t'.length ≤ n := by
                  simp only [List.length_nil, List.length_cons] at hlen ⊢
                  omega
                have h_loc_7765 : SchemeOverField.transform_ideal_sheaves ([] : List Y.IdealSheafData)
                    = SchemeOverField.transform_ideal_sheaves t' := by
                  simpa [SchemeOverField.transform_ideal_sheaves] using h_loc_2669
                obtain ⟨r⟩ := ih [] t' hlen' h_loc_7765
                exact ⟨ideal_matching_cons_top_right r⟩
              · exfalso
                simp [SchemeOverField.transform_ideal_sheaves, hD'] at h_loc_2669
      | cons D t =>
          by_cases hD : D = ⊤
          · subst hD
            have hlen' : t.length + L'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            have h_loc_7765 : SchemeOverField.transform_ideal_sheaves t = SchemeOverField.transform_ideal_sheaves L' := by
              simpa [SchemeOverField.transform_ideal_sheaves] using h_loc_2669
            obtain ⟨r⟩ := ih t L' hlen' h_loc_7765
            exact ⟨ideal_matching_cons_top_left r⟩
          · cases L' with
            | nil =>
                exfalso
                simp [SchemeOverField.transform_ideal_sheaves, hD] at h_loc_2669
            | cons D' t' =>
                by_cases hD' : D' = ⊤
                · subst hD'
                  have hlen' : (D :: t).length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  have h_loc_7765 : SchemeOverField.transform_ideal_sheaves (D :: t)
                      = SchemeOverField.transform_ideal_sheaves t' := by
                    simpa [SchemeOverField.transform_ideal_sheaves, hD] using h_loc_2669
                  obtain ⟨r⟩ := ih (D :: t) t' hlen' h_loc_7765
                  exact ⟨ideal_matching_cons_top_right r⟩
                · have hcons : D = D' ∧ SchemeOverField.transform_ideal_sheaves t
                      = SchemeOverField.transform_ideal_sheaves t' := by
                    simpa [SchemeOverField.transform_ideal_sheaves, hD, hD'] using h_loc_2669
                  obtain ⟨rfl, h_loc_7765⟩ := hcons
                  have hlen' : t.length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen
                    omega
                  obtain ⟨r⟩ := ih t t' hlen' h_loc_7765
                  exact ⟨matching_cons _ r⟩

theorem matching_of_boundary_relation {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation L L') : Nonempty (IdealSheafListMatching L L') := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq] at h
  exact matching_of_transform_eq (L.length + L'.length) L L' le_rfl h

theorem boundary_relation_refl {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    SchemeOverField.boundary_list_relation L L :=
  SchemeOverField.boundary_list_relation.exists_root_reflection_matrix L

theorem boundary_list_relation_symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation L L') : SchemeOverField.boundary_list_relation L' L :=
  h.symm

theorem boundary_list_relation_trans {Y : Scheme.{u}} {L L' L'' : List Y.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation L L') (h' : SchemeOverField.boundary_list_relation L' L'') :
    SchemeOverField.boundary_list_relation L L'' :=
  h.trans h'

theorem boundary_relation_append_2 {Y : Scheme.{u}} {L₁ L₁' L₂ L₂' : List Y.IdealSheafData}
    (h₁ : SchemeOverField.boundary_list_relation L₁ L₁') (h₂ : SchemeOverField.boundary_list_relation L₂ L₂') :
    SchemeOverField.boundary_list_relation (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.boundary_relation_append h₂

private theorem support_top_1 {Y : Scheme.{u}} :
    (↑(⊤ : Y.IdealSheafData).support : Set ↥Y) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty
    (⊤ : Y.IdealSheafData)).1 rfl

private theorem indexed_product_eq_top_of_mem_top {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) {j : Fin L.length} (hj : j ∈ J) (hg : L.get j = ⊤) :
    indexed_ideal_product L J = ⊤ := by
  rw [indexed_ideal_product_eq_sup]
  refine top_le_iff.mp ?_
  have h2 : L.get j ≤ ⨆ j' ∈ J, L.get j' :=
    le_iSup₂ (f := fun (j' : Fin L.length) (_ : j' ∈ J) => L.get j') j hj
  rw [hg] at h2
  exact h2

private theorem boundary_ne_top_of_stratum {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ exists_independent_linear_projections L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  intro j hj hg
  have h1 : indexed_ideal_product L J = ⊤ := indexed_product_eq_top_of_mem_top L J hj hg
  have h2 : C ⊆ (↑(indexed_ideal_product L J).support : Set ↥Y) := by
    simp only [exists_independent_linear_projections, Set.mem_ofPred_eq] at hC
    exact hC.2.1
  rw [h1, support_top_1] at h2
  exact (is_irreducible_of_mem_stratum_components hC).1.ne_empty (Set.subset_empty_iff.1 h2)

private theorem projection_congr_of_product_eq {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (J : Finset (Fin L.length)) (J' : Finset (Fin L'.length))
    (h_loc_5482 : indexed_ideal_product L J = indexed_ideal_product L' J') : exists_independent_linear_projections L J = exists_independent_linear_projections L' J' := by
  unfold exists_independent_linear_projections
  rw [h_loc_5482]

private theorem matching_indexed_product {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (J : Finset (Fin L.length)) (hlo_168 : ∀ j ∈ J, L.get j ≠ ⊤) :
    indexed_ideal_product L J = indexed_ideal_product L' (rel.eventually_siegel_family_estimate J) := by
  rw [indexed_ideal_product_eq_sup, indexed_ideal_product_eq_sup]
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨a, ha⟩ := rel.exists_index_of_ne_top j (hlo_168 j hj)
    have hmem : rel.list_index a ∈ rel.eventually_siegel_family_estimate J :=
      (rel.mem_transported_indices_iff J _).2 ⟨a, rfl, by rw [ha]; exact hj⟩
    have h1 : L.get j = L'.get (rel.list_index a) := by
      rw [← ha]; exact rel.get_eq a
    rw [h1]
    exact le_iSup₂ (f := fun (i : Fin L'.length) (_ : i ∈ rel.eventually_siegel_family_estimate J) => L'.get i)
      (rel.list_index a) hmem
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨a, hai, haJ⟩ := (rel.mem_transported_indices_iff J i).1 hi
    have h1 : L'.get i = L.get (rel.index_map_2 a) := by
      rw [← hai]; exact (rel.get_eq a).symm
    rw [h1]
    exact le_iSup₂ (f := fun (j : Fin L.length) (_ : j ∈ J) => L.get j) (rel.index_map_2 a) haJ

private theorem image_index_map_eq {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (J : Finset (Fin L.length)) (hlo_168 : ∀ j ∈ J, L.get j ≠ ⊤) :
    Finset.image rel.index_map_2 (rel.torus_approximation_of_linear_maps J) = J := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact (rel.mem_boundary_preimage_iff J a).1 ha
  · intro hj
    obtain ⟨a, ha⟩ := rel.exists_index_of_ne_top j (hlo_168 j hj)
    refine Finset.mem_image.2 ⟨a, ?_, ha⟩
    exact (rel.mem_boundary_preimage_iff J a).2 (by rw [ha]; exact hj)

private theorem card_boundary_indices {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (J : Finset (Fin L.length)) (hlo_168 : ∀ j ∈ J, L.get j ≠ ⊤) :
    (rel.eventually_siegel_family_estimate J).card = J.card := by
  have h1 : (rel.eventually_siegel_family_estimate J).card = (rel.torus_approximation_of_linear_maps J).card :=
    Finset.card_image_of_injective _ rel.strict_mono_index.injective
  have h2 : (Finset.image rel.index_map_2 (rel.torus_approximation_of_linear_maps J)).card = (rel.torus_approximation_of_linear_maps J).card :=
    Finset.card_image_of_injective _ rel.strict_mono_index_1.injective
  rw [image_index_map_eq rel J hlo_168] at h2
  rw [h1, ← h2]

private theorem stratum_condition_of_boundary_relation {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') {I : Y.IdealSheafData} {m r : ℕ} {J : Finset (Fin L.length)}
    {C : Set ↥Y} (hc : ideal_stratum_condition I m L r J C) : ideal_stratum_condition I m L' r (rel.eventually_siegel_family_estimate J) C := by
  unfold ideal_stratum_condition at hc ⊢
  obtain ⟨hcard, hC, horder⟩ := hc
  have hlo_168 : ∀ j ∈ J, L.get j ≠ ⊤ := boundary_ne_top_of_stratum hC
  refine ⟨?_, ?_, horder⟩
  · rw [card_boundary_indices rel J hlo_168]
    exact hcard
  · rw [← projection_congr_of_product_eq J (rel.eventually_siegel_family_estimate J) (matching_indexed_product rel J hlo_168)]
    exact hC

private theorem boundary_order_index_congr {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    boundary_order_index I m L = boundary_order_index I m L' := by
  have h_loc_12981 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        ideal_stratum_condition I m L r J C}
      = {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L'.length)) (C : Set ↥Y),
        ideal_stratum_condition I m L' r J C} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.eventually_siegel_family_estimate J, C, stratum_condition_of_boundary_relation rel hc⟩
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.symm.eventually_siegel_family_estimate J, C, stratum_condition_of_boundary_relation rel.symm hc⟩
  unfold boundary_order_index
  exact congrArg sInf h_loc_12981

private theorem stratum_order_sup_le_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (I : Y.IdealSheafData) (m r : ℕ) :
    (⨆ (J : Finset (Fin L.length)) (C : Set ↥Y) (_ : ideal_stratum_condition I m L r J C), ideal_sheaf_order_on I C) ≤
      ⨆ (J : Finset (Fin L'.length)) (C : Set ↥Y) (_ : ideal_stratum_condition I m L' r J C),
        ideal_sheaf_order_on I C := by
  refine iSup_le fun J => iSup_le fun C => iSup_le fun hc => ?_
  exact le_iSup_of_le (rel.eventually_siegel_family_estimate J)
    (le_iSup_of_le C (le_iSup_of_le (stratum_condition_of_boundary_relation rel hc) le_rfl))

private theorem marked_ideal_order_eq_of_relation {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    marked_ideal_order I m L = marked_ideal_order I m L' := by
  have stable_subspace_of_commuting_span : boundary_order_index I m L = boundary_order_index I m L' := boundary_order_index_congr rel I m
  unfold marked_ideal_order
  rw [stable_subspace_of_commuting_span]
  exact le_antisymm (stratum_order_sup_le_of_matching rel I m _) (stratum_order_sup_le_of_matching rel.symm I m _)

private theorem ne_top_of_local_reconstruction {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (blo_104 : local_reconstruction_condition I m L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  unfold local_reconstruction_condition at blo_104
  obtain ⟨C, hc, -⟩ := blo_104
  unfold ideal_stratum_condition at hc
  exact boundary_ne_top_of_stratum hc.2.1

private theorem card_eq_boundary_order_index_1 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (blo_104 : local_reconstruction_condition I m L J) :
    J.card = boundary_order_index I m L := by
  unfold local_reconstruction_condition at blo_104
  obtain ⟨C, hc, -⟩ := blo_104
  unfold ideal_stratum_condition at hc
  exact hc.1

private theorem reconstruction_condition_reindex {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (I : Y.IdealSheafData) (m : ℕ) {J : Finset (Fin L.length)}
    (blo_104 : local_reconstruction_condition I m L J) : local_reconstruction_condition I m L' (rel.eventually_siegel_family_estimate J) := by
  unfold local_reconstruction_condition at blo_104 ⊢
  obtain ⟨C, hc, h_loc_11950⟩ := blo_104
  refine ⟨C, ?_, ?_⟩
  · rw [← boundary_order_index_congr rel I m]
    exact stratum_condition_of_boundary_relation rel hc
  · rw [h_loc_11950]
    exact marked_ideal_order_eq_of_relation rel I m

private theorem selected_indices_minimal {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J) :
    local_reconstruction_condition I m L (selected_ideal_indices I m L) ∧
      ∀ K : Finset (Fin L.length), local_reconstruction_condition I m L K →
        chart_index K ≤ chart_index (selected_ideal_indices I m L) := by
  have eva_108 : ({c : ℕ | ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧
      chart_index J = c}).Nonempty := by
    obtain ⟨J, blo_104⟩ := hex
    exact ⟨chart_index J, J, blo_104, rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧
      chart_index J = c} := by
    refine ⟨∑ j : Fin L.length, 2 ^ (L.length - 1 - (j : ℕ)), ?_⟩
    rintro c ⟨J, -, rfl⟩
    unfold chart_index
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hmem : boundary_complexity I m L ∈ {c : ℕ | ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧
      chart_index J = c} := by
    unfold boundary_complexity
    exact Nat.sSup_mem eva_108 hbdd
  obtain ⟨J₀, hJ₀, h_loc_4981⟩ := hmem
  have h_exists_124 : ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧ chart_index J = boundary_complexity I m L :=
    ⟨J₀, hJ₀, h_loc_4981⟩
  have hch : selected_ideal_indices I m L = h_exists_124.choose := by
    unfold selected_ideal_indices
    exact dif_pos h_exists_124
  have hspec := h_exists_124.choose_spec
  rw [← hch] at hspec
  refine ⟨hspec.1, fun K hK => ?_⟩
  rw [hspec.2]
  unfold boundary_complexity
  exact le_csSup hbdd ⟨K, hK, rfl⟩

private theorem selected_indices_eq_empty {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ¬ ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J) :
    selected_ideal_indices I m L = ∅ := by
  have hno : ¬ ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J ∧ chart_index J = boundary_complexity I m L := by
    rintro ⟨J, blo_104, -⟩
    exact hex ⟨J, blo_104⟩
  unfold selected_ideal_indices
  exact dif_neg hno

private theorem selected_indices_eq_of_maximal {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (blo_104 : local_reconstruction_condition I m L J)
    (hmax : ∀ K : Finset (Fin L.length), local_reconstruction_condition I m L K → chart_index K ≤ chart_index J) :
    selected_ideal_indices I m L = J := by
  obtain ⟨hb, valuation_polynomial_data⟩ := selected_indices_minimal I m L ⟨J, blo_104⟩
  have h1 : chart_index (selected_ideal_indices I m L) = chart_index J :=
    le_antisymm (hmax _ hb) (valuation_polynomial_data J blo_104)
  exact chart_index_injective h1

private theorem selected_boundary_ne_top {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : ∀ j ∈ selected_ideal_indices I m L, L.get j ≠ ⊤ := by
  by_cases hex : ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J
  · exact ne_top_of_local_reconstruction I m L (selected_indices_minimal I m L hex).1
  · rw [selected_indices_eq_empty I m L hex]
    intro j hj
    exact absurd hj (by simp)

private theorem chart_index_lt_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (J K : Finset (Fin L.length))
    (blo_104 : ∀ j ∈ J, L.get j ≠ ⊤) (hK : ∀ j ∈ K, L.get j ≠ ⊤) (hcard : J.card = K.card) :
    chart_index (rel.eventually_siegel_family_estimate K) < chart_index (rel.eventually_siegel_family_estimate J) ↔
      chart_index K < chart_index J := by
  have h_loc_25005 : (rel.eventually_siegel_family_estimate J).card = (rel.eventually_siegel_family_estimate K).card := by
    rw [card_boundary_indices rel J blo_104, card_boundary_indices rel K hK]
    exact hcard
  have e1 := lex_iff_indices_lex (rel.eventually_siegel_family_estimate J) (rel.eventually_siegel_family_estimate K) h_loc_25005
  have e2 := lex_iff_indices_lex J K hcard
  have htJ : rel.eventually_siegel_family_estimate J = Finset.image rel.list_index (rel.torus_approximation_of_linear_maps J) := rfl
  have backward_orbit_weight_2 : rel.eventually_siegel_family_estimate K = Finset.image rel.list_index (rel.torus_approximation_of_linear_maps K) := rfl
  have hA := lex_indices_image_iff rel.list_index rel.strict_mono_index
    (rel.torus_approximation_of_linear_maps J) (rel.torus_approximation_of_linear_maps K)
  have hB := lex_indices_image_iff rel.index_map_2 rel.strict_mono_index_1
    (rel.torus_approximation_of_linear_maps J) (rel.torus_approximation_of_linear_maps K)
  rw [image_index_map_eq rel J blo_104, image_index_map_eq rel K hK] at hB
  rw [e1, e2, htJ, backward_orbit_weight_2, hA, hB]

private theorem matching_indices_symm_cancel {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (K : Finset (Fin L'.length)) (hK : ∀ i ∈ K, L'.get i ≠ ⊤) :
    rel.eventually_siegel_family_estimate (rel.symm.eventually_siegel_family_estimate K) = K := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, hai, haK⟩ := (rel.mem_transported_indices_iff _ i).1 hi
    obtain ⟨b, hb1, hb2⟩ := (IdealSheafListMatching.mem_transported_indices_iff rel.symm K (rel.index_map_2 a)).1 haK
    have hba : b = a := rel.strict_mono_index_1.injective hb1
    subst hba
    rw [← hai]
    exact hb2
  · intro hi
    obtain ⟨a, ha⟩ := rel.covers_non_top_indices i (hK i hi)
    refine (rel.mem_transported_indices_iff _ i).2 ⟨a, ha, ?_⟩
    refine (IdealSheafListMatching.mem_transported_indices_iff rel.symm K (rel.index_map_2 a)).2 ⟨a, rfl, ?_⟩
    show rel.list_index a ∈ K
    rw [ha]
    exact hi

private theorem selected_indices_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    selected_ideal_indices I m L' = rel.eventually_siegel_family_estimate (selected_ideal_indices I m L) := by
  by_cases hex : ∃ J : Finset (Fin L.length), local_reconstruction_condition I m L J
  · obtain ⟨h_loc_2824, valuation_polynomial_data⟩ := selected_indices_minimal I m L hex
    refine selected_indices_eq_of_maximal I m L' (reconstruction_condition_reindex rel I m h_loc_2824) ?_
    intro K hK
    have hK0 : local_reconstruction_condition I m L (rel.symm.eventually_siegel_family_estimate K) := reconstruction_condition_reindex rel.symm I m hK
    have h_loc_5 : rel.eventually_siegel_family_estimate (rel.symm.eventually_siegel_family_estimate K) = K :=
      matching_indices_symm_cancel rel K (ne_top_of_local_reconstruction I m L' hK)
    have hcard : (rel.symm.eventually_siegel_family_estimate K).card = (selected_ideal_indices I m L).card := by
      rw [card_eq_boundary_order_index_1 I m L hK0, card_eq_boundary_order_index_1 I m L h_loc_2824]
    have hlt := chart_index_lt_matching rel (rel.symm.eventually_siegel_family_estimate K) (selected_ideal_indices I m L)
      (ne_top_of_local_reconstruction I m L hK0) (ne_top_of_local_reconstruction I m L h_loc_2824) hcard
    have hnot : ¬ (chart_index (selected_ideal_indices I m L) < chart_index (rel.symm.eventually_siegel_family_estimate K)) :=
      not_lt.2 (valuation_polynomial_data _ hK0)
    have h_lt_919 : ¬ (chart_index (rel.eventually_siegel_family_estimate (selected_ideal_indices I m L)) <
        chart_index (rel.eventually_siegel_family_estimate (rel.symm.eventually_siegel_family_estimate K))) := fun hc => hnot (hlt.1 hc)
    rw [h_loc_5] at h_lt_919
    exact not_lt.1 h_lt_919
  · have hex' : ¬ ∃ J : Finset (Fin L'.length), local_reconstruction_condition I m L' J := by
      rintro ⟨J, blo_104⟩
      exact hex ⟨rel.symm.eventually_siegel_family_estimate J, reconstruction_condition_reindex rel.symm I m blo_104⟩
    rw [selected_indices_eq_empty I m L' hex', selected_indices_eq_empty I m L hex]
    symm
    ext i
    constructor
    · intro hi
      obtain ⟨a, -, ha⟩ := (rel.mem_transported_indices_iff _ i).1 hi
      exact absurd ha (by simp)
    · intro hi
      exact absurd hi (by simp)

private theorem boundary_invariant_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    boundary_center_locus I m L = boundary_center_locus I m L' := by
  have stable_subspace_of_commuting_span := boundary_order_index_congr rel I m
  have hmax := marked_ideal_order_eq_of_relation rel I m
  have hch := selected_indices_of_matching rel I m
  have hlo_168 := selected_boundary_ne_top I m L
  have hlo_120 : rel.symm.eventually_siegel_family_estimate (rel.eventually_siegel_family_estimate (selected_ideal_indices I m L)) = selected_ideal_indices I m L :=
    matching_indices_symm_cancel rel.symm (selected_ideal_indices I m L) hlo_168
  have h_loc_12981 : {C : Set ↥Y | ideal_stratum_condition I m L (boundary_order_index I m L) (selected_ideal_indices I m L) C ∧
        ideal_sheaf_order_on I C = marked_ideal_order I m L}
      = {C : Set ↥Y | ideal_stratum_condition I m L' (boundary_order_index I m L') (selected_ideal_indices I m L') C ∧
        ideal_sheaf_order_on I C = marked_ideal_order I m L'} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [hch, ← stable_subspace_of_commuting_span, ← hmax]
    constructor
    · rintro ⟨hc, h_loc_11950⟩
      exact ⟨stratum_condition_of_boundary_relation rel hc, h_loc_11950⟩
    · rintro ⟨hc, h_loc_11950⟩
      refine ⟨?_, h_loc_11950⟩
      have h2 := stratum_condition_of_boundary_relation rel.symm hc
      rwa [hlo_120] at h2
  unfold boundary_center_locus
  exact congrArg Set.sUnion h_loc_12981

private theorem subscheme_open_congr {Y : Scheme.{u}} {M M' : Y.IdealSheafData} {S S' : Set ↥Y}
    (hM : M = M') (hS : S = S')
    (h : IsOpen (⇑M.subschemeι ⁻¹' S)) (h' : IsOpen (⇑M'.subschemeι ⁻¹' S')) :
    ideal_of_open_image M.subschemeι (⇑M.subschemeι ⁻¹' S) h
      = ideal_of_open_image M'.subschemeι (⇑M'.subschemeι ⁻¹' S') h' := by
  subst hM
  subst hS
  rfl

private theorem combine_ideal_sheaves_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafListMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    combine_ideal_sheaves_1 I m L = combine_ideal_sheaves_1 I m L' := by
  have stable_subspace_of_commuting_span := boundary_order_index_congr rel I m
  have center_eq_comap_1 := boundary_invariant_of_matching rel I m
  have hint : indexed_ideal_product L (selected_ideal_indices I m L) = indexed_ideal_product L' (selected_ideal_indices I m L') := by
    rw [selected_indices_of_matching rel I m]
    exact matching_indexed_product rel (selected_ideal_indices I m L) (selected_boundary_ne_top I m L)
  have hiff : (boundary_order_index I m L ≠ 0 ∧
        IsOpen (⇑(indexed_ideal_product L (selected_ideal_indices I m L)).subschemeι ⁻¹' boundary_center_locus I m L))
      ↔ (boundary_order_index I m L' ≠ 0 ∧
        IsOpen (⇑(indexed_ideal_product L' (selected_ideal_indices I m L')).subschemeι ⁻¹' boundary_center_locus I m L')) := by
    rw [stable_subspace_of_commuting_span, hint, center_eq_comap_1]
  unfold combine_ideal_sheaves_1
  by_cases hc : boundary_order_index I m L ≠ 0 ∧
      IsOpen (⇑(indexed_ideal_product L (selected_ideal_indices I m L)).subschemeι ⁻¹' boundary_center_locus I m L)
  · rw [dif_pos hc, dif_pos (hiff.1 hc)]
    exact subscheme_open_congr hint center_eq_comap_1 _ _
  · rw [dif_neg hc, dif_neg (fun hx => hc (hiff.2 hx))]

theorem boundary_order_index_congr_1 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemeOverField.boundary_list_relation L L') :
    boundary_order_index I m L = boundary_order_index I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_relation h
  exact boundary_order_index_congr rel I m

theorem marked_ideal_order_congr {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemeOverField.boundary_list_relation L L') :
    marked_ideal_order I m L = marked_ideal_order I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_relation h
  exact marked_ideal_order_eq_of_relation rel I m

theorem marked_ideal_list_congr {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemeOverField.boundary_list_relation L L') :
    boundary_center_locus I m L = boundary_center_locus I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_relation h
  exact boundary_invariant_of_matching rel I m

theorem combined_ideal_boundary_congr {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemeOverField.boundary_list_relation L L') :
    combine_ideal_sheaves_1 I m L = combine_ideal_sheaves_1 I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_relation h
  exact combine_ideal_sheaves_matching rel I m

theorem combine_ideal_sheaves_congr {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemeOverField.boundary_list_relation L L')
    (h_arg_13442 : {J : Finset (Fin L.length) | local_reconstruction_condition I m L J}.Finite) :
    combine_ideal_sheaves_1 I m L = combine_ideal_sheaves_1 I m L' :=
  combined_ideal_boundary_congr I m h

end BlowupSequence

end SchemeGeometry_7
