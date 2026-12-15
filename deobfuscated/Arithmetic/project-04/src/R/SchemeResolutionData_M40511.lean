import Mathlib
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.MapComapId_M17065
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryIdealsEq_M76172
import R.ComapNeTopOfNeTop_M41129
import R.SchemeOverField_M99152

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem filter_map_eq_of_filter_eq {α : Type*} (p : α → Bool) (g : α → α)
    (hpg : ∀ a, p a = false → p (g a) = false) {A B : List α}
    (hAB : List.filter p A = List.filter p B) :
    List.filter p (A.map g) = List.filter p (B.map g) := by
  have key : ∀ L : List α,
      List.filter p (L.map g) = List.filter p ((List.filter p L).map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : p a = true
      · simp [List.filter_cons, ha, ih]
      · have ha' : p a = false := by simpa using ha
        have hga : p (g a) = false := hpg a ha'
        simp [ha', hga, ih]
  rw [key A, key B, hAB]

private theorem boundary_relation_map {X : Scheme.{u}} (g : X.IdealSheafData → X.IdealSheafData)
    (hg : g ⊤ = ⊤) {A B : List X.IdealSheafData} (h : SchemeOverField.boundary_list_relation A B) :
    SchemeOverField.boundary_list_relation (A.map g) (B.map g) := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq] at h ⊢
  unfold SchemeOverField.transform_ideal_sheaves at h ⊢
  refine filter_map_eq_of_filter_eq _ g ?_ h
  intro a ha
  have ha' : a = ⊤ := by simpa using ha
  subst ha'
  simp [hg]

private theorem boundary_relation_take_pred {X : Scheme.{u}} (Z : X.IdealSheafData)
    (A B : List X.IdealSheafData) (a b : ℕ) (ha : a < A.length) (hb : b < B.length)
    (h : SchemeOverField.boundary_list_relation (A.eraseIdx a) (B.eraseIdx b)) :
    SchemeOverField.boundary_list_relation
      (List.take (A.length - 1)
        ((List.map (transform_ideal_sheaf (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) A)
          ++ [pullback_ideal_sheaf (𝟙 X) Z]).eraseIdx a))
      (List.take (B.length - 1)
        ((List.map (transform_ideal_sheaf (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
          ++ [pullback_ideal_sheaf (𝟙 X) Z]).eraseIdx b)) := by
  have hcomap : ∀ I : X.IdealSheafData, I.comap (𝟙 X) = I := by
    intro I
    simp
  have hgtop : (fun D : X.IdealSheafData => transform_ideal_sheaf (𝟙 X) Z (D.comap (𝟙 X))) ⊤
      = (⊤ : X.IdealSheafData) := by
    show transform_ideal_sheaf (𝟙 X) Z ((⊤ : X.IdealSheafData).comap (𝟙 X)) = ⊤
    rw [hcomap]
    have h1 := comap_le_transform_1 (𝟙 X) Z (⊤ : X.IdealSheafData)
    rw [hcomap] at h1
    exact le_antisymm le_top h1
  have key : ∀ (C : List X.IdealSheafData) (c : ℕ), c < C.length →
      List.take (C.length - 1)
        ((List.map (transform_ideal_sheaf (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) C)
          ++ [pullback_ideal_sheaf (𝟙 X) Z]).eraseIdx c)
        = List.map (fun D : X.IdealSheafData => transform_ideal_sheaf (𝟙 X) Z (D.comap (𝟙 X)))
            (C.eraseIdx c) := by
    intro C c hc
    have hlen : (List.map (fun D : X.IdealSheafData =>
        transform_ideal_sheaf (𝟙 X) Z (D.comap (𝟙 X))) (C.eraseIdx c)).length = C.length - 1 := by
      rw [List.length_map]
      exact List.length_eraseIdx_of_lt hc
    have is_unit_of_matrix_base_change : ∀ f : X.IdealSheafData → X.IdealSheafData, c < (C.map f).length := by
      intro f
      rw [List.length_map]
      exact hc
    simp only [List.map_map, Function.comp_def]
    rw [List.eraseIdx_append_of_lt_length (is_unit_of_matrix_base_change _)]
    rw [List.eraseIdx_map, ← hlen, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  rw [key A a ha, key B b hb]
  exact boundary_relation_map (fun D : X.IdealSheafData => transform_ideal_sheaf (𝟙 X) Z (D.comap (𝟙 X)))
    hgtop h

theorem boundary_ideal_eq_of_get_eq (T : SchemeOverField.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    boundary_ideal (T.with_boundary L₂) j₂ hj₂ = boundary_ideal (T.with_boundary L₁) j₁ hj₁ := by
  unfold boundary_ideal
  rw [boundary_ideal_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  rfl

theorem boundary_congr_of_erase (T : SchemeOverField.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (L₂.eraseIdx j₂) (L₁.eraseIdx j₁)) :
    SchemeOverField.boundary_list_relation
      (List.take (L₂.length - 1) ((boundary_at_index (T.with_boundary L₂) j₂ hj₂).eraseIdx j₂))
      (List.take (L₁.length - 1) ((boundary_at_index (T.with_boundary L₁) j₁ hj₁).eraseIdx j₁)) := by
  unfold boundary_at_index
  rw [boundary_ideal_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  exact boundary_relation_take_pred
    (boundary_ideal_sheaf (T.with_boundary L₂) j₂ hj₂) L₂ L₁ j₂ j₁ hj₂ hj₁ h_loc_14001

theorem scheme_resolution_data : SchemeIdealListLaws.{u} :=
  ⟨smooth_identity, surjective_identity, boundary_ideal_eq_of_get_eq, boundary_congr_of_erase⟩

end SchemeGeometry

end SchemeGeometry_7

end
