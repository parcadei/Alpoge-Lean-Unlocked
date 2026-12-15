import Mathlib
import R.RestrictCoordinateIdeal_M86799
import R.AppTopCompApply_M67315
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private def reindex_sequence (j i : ℕ) : ℕ := if i < j then i else i + 1

private theorem reindex_sequence_ne (j i : ℕ) : reindex_sequence j i ≠ j := by
  unfold reindex_sequence
  split_ifs with h <;> omega

private theorem reindex_sequence_injective (j i i' : ℕ) (h : reindex_sequence j i = reindex_sequence j i') : i = i' := by
  unfold reindex_sequence at h
  split_ifs at h <;> omega

private theorem get_elem_erase_idx {α : Type u} (l : List α) (j i : ℕ)
    (hi : i < (l.eraseIdx j).length) (hs : reindex_sequence j i < l.length) :
    (l.eraseIdx j)[i]'hi = l[reindex_sequence j i]'hs := by
  unfold reindex_sequence at hs ⊢
  rw [List.getElem_eraseIdx]
  split <;> simp [*]

private def complement_index (m : ℕ) (S : Finset (Fin m)) (s : Fin m) : Option (Fin (m - S.card)) :=
  if hs : s ∈ S then none else some (Classical.choose (exists_complement_index m S hs))

private theorem mem_of_complement_index_eq_none (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (h : complement_index m S s = none) : s ∈ S := by
  by_contra hs
  unfold complement_index at h
  rw [dif_neg hs] at h
  simp at h

private theorem complement_embedding_of_some (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (u : Fin (m - S.card)) (h : complement_index m S s = some u) : complement_order_embedding m S u = s := by
  by_cases hs : s ∈ S
  · exfalso
    unfold complement_index at h
    rw [dif_pos hs] at h
    simp at h
  · unfold complement_index at h
    rw [dif_neg hs] at h
    have hu : Classical.choose (exists_complement_index m S hs) = u := Option.some.inj h
    rw [← hu]
    exact Classical.choose_spec (exists_complement_index m S hs)

private def reindex_remaining_coordinate {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (a : ℕ → Option (Fin m))
    (i : ℕ) : Option (Fin (m - S.card)) :=
  (a (reindex_sequence j i)).bind (complement_index m S)

private theorem reindex_some_complement {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (u : Fin (m - S.card))
    (h : reindex_remaining_coordinate S j a i = some u) : a (reindex_sequence j i) = some (complement_order_embedding m S u) := by
  rcases hs : a (reindex_sequence j i) with _ | s
  · exfalso
    unfold reindex_remaining_coordinate at h
    rw [hs] at h
    simp at h
  · have h' : complement_index m S s = some u := by
      unfold reindex_remaining_coordinate at h
      rw [hs] at h
      exact h
    rw [complement_embedding_of_some m S s u h']

private theorem reindexed_none_or_mem {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (h : reindex_remaining_coordinate S j a i = none) :
    a (reindex_sequence j i) = none ∨ ∃ s, a (reindex_sequence j i) = some s ∧ s ∈ S := by
  rcases hs : a (reindex_sequence j i) with _ | s
  · exact Or.inl rfl
  · refine Or.inr ⟨s, rfl, ?_⟩
    have h' : complement_index m S s = none := by
      unfold reindex_remaining_coordinate at h
      rw [hs] at h
      exact h
    exact mem_of_complement_index_eq_none m S s h'

theorem exists_etale_boundary_coordinates {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (L : List Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart q U m)
      (a : ℕ → Option (Fin m)),
      (∀ i < L.length, ∀ i' < L.length, ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < L.length), a i = none → restrict_ideal_sheaf L[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < L.length) (t : Fin m),
        a i = some t → restrict_ideal_sheaf L[i] U = c.coordinate_stratum_ideal_1 {t})) :
    ideal_sheaves_over_field q L := by
  refine (boundary_condition_iff q L).mpr ⟨?_, fun x => boundary_chart_criterion (h x)⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine field_condition_of_coordinate_stratum _ ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

theorem exists_boundary_subscheme_chart {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (j : ℕ) (hj : j < E.length) (z : ↥((E[j]'hj).subscheme)) :
    ∃ (U : ((E[j]'hj).subscheme).Opens) (_ : z ∈ U) (m : ℕ)
      (c : EtaleCoordinateChart ((E[j]'hj).subschemeι ≫ p) U m) (a : ℕ → Option (Fin m)),
      (∀ i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ i' < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        a i = none →
          restrict_ideal_sheaf (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length)
        (t : Fin m), a i = some t →
          restrict_ideal_sheaf (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U =
            c.coordinate_stratum_ideal_1 {t}) := by
  classical
  obtain ⟨-, hpos⟩ := (boundary_condition_iff p E).mp hE
  have hx : (E[j]'hj).subschemeι.base z ∈ (E[j]'hj).support := by
    have hmem : (E[j]'hj).subschemeι.base z ∈ Set.range (E[j]'hj).subschemeι.base :=
      Set.mem_range_self z
    simpa using hmem
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos ((E[j]'hj).subschemeι.base z)).exists_siegel_combination_matrix
  obtain ⟨V, h_loc_5647, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := h_loc_5647
  rcases haj : a j with _ | t
  · refine absurd hx ?_
    refine AlgebraicGeometry.Scheme.IdealSheafData.not_mem_support_of_comap_top _ ?_ hxU
    rw [← restrict_ideal_sheaf_eq_comap_1]
    exact h2 j hj haj
  · have h_mem_1337 : z ∈ (E[j]'hj).subschemeι ⁻¹ᵁ V := hxV
    have h_le_4927 : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrict_ideal_sheaf (E[i]'hi) V = ⊤ :=
      fun i hi hn => restrict_eq_top_of_le _ hVU (h2 i hi hn)
    have h_loc_8690 : ∀ (i : ℕ) (hi : i < E.length) (s : Fin m), a i = some s →
        restrict_ideal_sheaf (E[i]'hi) V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {s} :=
      fun i hi s eval2_smul_of_is_homogeneous => restrict_coordinate_ideal hVU c (E[i]'hi) {s} (h3 i hi s eval2_smul_of_is_homogeneous)
    have h_loc_6571 : restrict_ideal_sheaf (E[j]'hj) V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {t} := h_loc_8690 j hj t haj
    have hlen : ∀ i, i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length →
        reindex_sequence j i < E.length := by
      intro i hi
      rw [List.length_map] at hi
      have h0 := List.length_eraseIdx_add_one hj
      unfold reindex_sequence
      split_ifs with hc <;> omega
    have helem : ∀ (i : ℕ)
        (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]'hi =
          (E[reindex_sequence j i]'(hlen i hi)).comap (E[j]'hj).subschemeι := by
      intro i hi
      have hi' : i < (E.eraseIdx j).length := by
        rw [List.length_map] at hi
        exact hi
      have he : (E.eraseIdx j)[i]'hi' = E[reindex_sequence j i]'(hlen i hi) :=
        get_elem_erase_idx E j i hi' (hlen i hi)
      rw [List.getElem_map]
      exact congrArg (fun D => D.comap (E[j]'hj).subschemeι) he
    refine ⟨(E[j]'hj).subschemeι ⁻¹ᵁ V, h_mem_1337, m - ({t} : Finset (Fin m)).card,
      (c.exists_algebraically_closed_lift hVU).restrict_etale_chart hV (E[j]'hj) {t} h_loc_6571,
      reindex_remaining_coordinate {t} j a, ?_, ?_, ?_⟩
    · intro i hi i' hi' u hu hu'
      exact reindex_sequence_injective j i i'
        (h1 (reindex_sequence j i) (hlen i hi) (reindex_sequence j i') (hlen i' hi')
          (complement_order_embedding m {t} u) (reindex_some_complement {t} j a i u hu)
          (reindex_some_complement {t} j a i' u hu'))
    · intro i hi hn
      rw [helem i hi]
      rcases reindexed_none_or_mem {t} j a i hn with hnone | ⟨s, hsome, h_mem_2222⟩
      · exact restrict_comap_top_of_restrict_top (E[j]'hj) V _
          (h_le_4927 (reindex_sequence j i) (hlen i hi) hnone)
      · exfalso
        have h0 : a (reindex_sequence j i) = some t := by
          rw [hsome, Finset.mem_singleton.mp h_mem_2222]
        exact reindex_sequence_ne j i (h1 (reindex_sequence j i) (hlen i hi) j hj t h0 haj)
    · intro i hi u hu
      rw [helem i hi]
      exact (c.exists_algebraically_closed_lift hVU).restrict_coordinate_to_stratum hV (E[j]'hj) {t} h_loc_6571 u
        (E[reindex_sequence j i]'(hlen i hi))
        (h_loc_8690 (reindex_sequence j i) (hlen i hi) (complement_order_embedding m {t} u)
          (reindex_some_complement {t} j a i u hu))

theorem boundary_erase_over_field {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (j : ℕ) (hj : j < E.length) :
    ideal_sheaves_over_field ((E[j]'hj).subschemeι ≫ p)
      ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι) :=
  exists_etale_boundary_coordinates ((E[j]'hj).subschemeι ≫ p)
    ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)
    (exists_boundary_subscheme_chart p E hE j hj)

theorem ideal_sheaves_over_field_take {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (n : ℕ) : ideal_sheaves_over_field p (E.take n) := by
  obtain ⟨eval2_smul_of_is_homogeneous, hpos⟩ := (boundary_condition_iff p E).mp hE
  have hlen : (E.take n).length ≤ E.length := List.length_take_le' ..
  refine (boundary_condition_iff p (E.take n)).mpr
    ⟨fun D hD => eval2_smul_of_is_homogeneous D (List.mem_of_mem_take hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos x).exists_siegel_combination_matrix
  refine boundary_chart_criterion ⟨U, hxU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi i' hi' t hai h_arg_3033
    exact h1 i (lt_of_lt_of_le hi hlen) i' (lt_of_lt_of_le hi' hlen) t hai h_arg_3033
  · intro i hi hn
    rw [List.getElem_take]
    exact h2 i _ hn
  · intro i hi t hai
    rw [List.getElem_take]
    exact h3 i _ t hai

theorem ideal_sheaves_over_field_restrict_component {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (j : ℕ) (hj : j < E.length) (D : X.IdealSheafData) (hD : E[j]'hj = D) :
    ideal_sheaves_over_field (D.subschemeι ≫ p)
      ((E.eraseIdx j).map fun F => F.comap D.subschemeι) := by
  subst hD
  exact boundary_erase_over_field p E hE j hj

theorem boundary_restriction_ideal_sheaves {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (j : ℕ) (hj : j < E.length) (n : ℕ) :
    ideal_sheaves_over_field ((E[j]'hj).subschemeι ≫ p)
      (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).take n) :=
  ideal_sheaves_over_field_take _ _ (boundary_erase_over_field p E hE j hj) n

end SchemeGeometry_7

end
