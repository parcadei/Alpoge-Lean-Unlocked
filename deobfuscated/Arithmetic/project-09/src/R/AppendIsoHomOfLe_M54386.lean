import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.AppendObjRight_M78032
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeTowerOver

private noncomputable def append_suffix_iso {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (s.append_reindexed_tower_maps t₁).obj i ≅ (s.append_reindexed_tower_maps t₂).obj i :=
  eqToIso (append_obj_right s t₁ hj hij) ≪≫ e j hjl ≪≫
    (eqToIso (append_obj_right s t₂ hj hij)).symm

private theorem tower_iso_restriction {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (append_suffix_iso s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (append_obj_right s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (append_obj_right s t₂ hj hij).symm := rfl

private theorem extend_index_congr {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (h_loc_15183 : j' ≤ t₁.length) :
    append_suffix_iso s t₁ t₂ e j i hij hj hjl = append_suffix_iso s t₁ t₂ e j' i hij' hj' h_loc_15183 := by
  subst h
  rfl

private noncomputable def append_prefix_iso {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (hi : i ≤ s.length + t₁.length) :
    (s.append_reindexed_tower_maps t₁).obj i ≅ (s.append_reindexed_tower_maps t₂).obj i :=
  if h : i ≤ s.length then
    eqToIso ((append_tower_obj_of_le s t₁ h).trans (append_tower_obj_of_le s t₂ h).symm)
  else
    append_suffix_iso s t₁ t₂ e (i - s.length) i (by omega) (by omega) (by omega)

private theorem append_iso_hom_of_le {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (append_prefix_iso s t₁ t₂ e i hi).hom =
      eqToHom ((append_tower_obj_of_le s t₁ h).trans (append_tower_obj_of_le s t₂ h).symm) := by
  unfold append_prefix_iso
  simp only [dif_pos h, eqToIso.hom]

private theorem append_stage_iso_right {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    append_prefix_iso s t₁ t₂ e i hi = append_suffix_iso s t₁ t₂ e j i hij hj hjl := by
  have eva_108 : ¬ i ≤ s.length := by omega
  unfold append_prefix_iso
  rw [dif_neg eva_108]
  exact extend_index_congr s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl

theorem extend_iso_zero {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (house_zero_2 : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (is_unit_of_matrix_base_change : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (h_exists_50 : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.append_reindexed_tower_maps t₁).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences (s.append_reindexed_tower_maps t₂).blowup_sequence_of_tower_with_centers := by
  have h_loc_24732 : (s.append_reindexed_tower_maps t₁).length = (s.append_reindexed_tower_maps t₂).length := by
    rw [append_length, append_length, hlen]
  refine tower_iso_of_compatible_steps (s.append_reindexed_tower_maps t₁) (s.append_reindexed_tower_maps t₂) h_loc_24732
    (fun i hi => append_prefix_iso s t₁ t₂ e i (hi.trans_eq (append_length s t₁))) ?_ ?_ ?_
  · simp only [append_iso_hom_of_le s t₁ t₂ e 0 (Nat.zero_le s.length), append_iso_zero_hom,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (append_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [append_iso_hom_of_le s t₁ t₂        e (i + 1) h1, append_iso_hom_of_le s t₁ t₂ e i hlt.le,
        append_map_of_lt_1 s t₂ hlt, append_map_of_lt_1       s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have h_lt_1285 : 0 < t₁.length := by omega
      have h_loc_4419 : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 h_loc_4419).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        is_unit_of_matrix_base_change 0 h_lt_1285
      simp only [append_stage_iso_right s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos h_loc_4419, tower_iso_restriction,
        append_iso_hom_of_le s t₁ t₂ e s.length le_rfl, append_tower_map_at_join,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% house_zero_2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_loc_7593 : i - s.length < t₁.length := by omega
      simp only [append_stage_iso_right s t₁ t₂ e (i    + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        append_stage_iso_right s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, tower_iso_restriction,
        append_map_of_length_lt s t₂ hgt, append_map_of_length_lt        s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (is_unit_of_matrix_base_change (i - s.length) h_loc_7593)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (append_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [append_iso_hom_of_le s t₁ t₂ e i hlt.le, append_tower_center_of_lt s t₂ hlt,
        append_tower_center_of_lt s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have h_lt_1285 : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← house_zero_2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [append_iso_hom_of_le s t₁ t₂ e s.length le_rfl, append_center_at_length,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← h_exists_50 0 h_lt_1285]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_loc_7593 : i - s.length < t₁.length := by omega
      simp only [append_stage_iso_right s t₁ t₂ e i (i  - s.length) (by omega) hj1 hj2, tower_iso_restriction,
        append_center_of_length_lt s t₂ hgt, append_center_of_length_lt        s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← h_exists_50 (i - s.length) h_loc_7593]
      simp only [← Scheme.IdealSheafData.comap_comp]

theorem append_terminal_ideal_tower {X : Scheme.{u}} (s : SchemeTowerOver X)
    (t₁ t₂ : SchemeTowerOver (s.obj s.length)) (h : t₁.blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences t₂.blowup_sequence_of_tower_with_centers) :
    (s.append_reindexed_tower_maps t₁).blowup_sequence_of_tower_with_centers.isomorphic_blowup_sequences (s.append_reindexed_tower_maps t₂).blowup_sequence_of_tower_with_centers := by
  obtain ⟨hlen, e, house_zero_2, is_unit_of_matrix_base_change, h_exists_50⟩ := h
  have level_ne_one : t₁.blowup_sequence_of_tower_with_centers.length = t₁.length := scheme_tower_of_centers_length t₁
  have exc_100 : t₂.blowup_sequence_of_tower_with_centers.length = t₂.length := scheme_tower_of_centers_length t₂
  refine extend_iso_zero s t₁ t₂ (by omega) (fun i hi => e i (by omega)) ?_ ?_ ?_
  · rw [← tower_of_centers_iso_zero t₂, ← tower_of_centers_iso_zero t₁]
    exact house_zero_2
  · intro i hi
    rw [← tower_of_centers_transition_map t₂ i, ← tower_of_centers_transition_map t₁ i]
    exact is_unit_of_matrix_base_change i (by omega)
  · intro i hi
    rw [← tower_center_eq t₂ i, ← tower_center_eq t₁ i]
    exact h_exists_50 i (by omega)

end SchemeTowerOver

namespace IdealSheafTowerWithProjections

theorem append_terminal_ideal_tower {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : IdealSheafTowerWithProjections p I m E)
    (T₁ T₂ : IdealSheafTowerWithProjections (S.proj S.length ≫ p) (S.ideal S.length) m (S.boundary S.length))
    (hinv : IdealSheafLocusInvariance.{u})
    (h : T₁.boundary_tower_of_maximal.toBlowupSequence_1.isomorphic_blowup_sequences T₂.boundary_tower_of_maximal.toBlowupSequence_1) :
    ((S.append_reindexed_tower_maps T₁ hinv).boundary_tower_of_maximal.toBlowupSequence_1).isomorphic_blowup_sequences
      ((S.append_reindexed_tower_maps T₂ hinv).boundary_tower_of_maximal.toBlowupSequence_1) := by
  rw [maximal_boundary_tower, maximal_boundary_tower] at h
  have key := SchemeTowerOver.append_terminal_ideal_tower S.toSchemeTowerOver T₁.toSchemeTowerOver
    T₂.toSchemeTowerOver h
  rw [maximal_boundary_tower, maximal_boundary_tower, append_underlying_tower,
    append_underlying_tower]
  exact key

end IdealSheafTowerWithProjections

end SchemeGeometry_7
