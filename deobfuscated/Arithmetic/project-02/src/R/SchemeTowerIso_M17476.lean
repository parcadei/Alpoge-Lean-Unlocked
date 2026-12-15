import Mathlib
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PlaneInterpolationBound_M40628
import R.StableUnderBaseChangedEndomorphism_M91027
import R.AppendIsoHomOfLe_M54386
import R.EventuallySiegelFamilyEstimate_M11996
import R.CartesianSchemeTowerMap_M00782
import R.SchemeTowerOver_M88987
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem transform_ideal_sheaf_top {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    transform_ideal_sheaf f Z ⊤ = ⊤ := by
  have h := comap_le_transform_1 f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ transform_ideal_sheaf f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem SchemeTowerOver.tower_transform_top {X : Scheme.{u}} (d : SchemeTowerOver X) (i : ℕ) :
    d.eventually_siegel_family_estimate i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [SchemeTowerOver.transform_tower_zero]
      simp
  | succ i ih =>
      rw [SchemeTowerOver.transform_tower_succ, ih, transform_ideal_sheaf_top]

structure SchemeTowerOver.SchemeTowerIso_1 {X : Scheme.{u}} (s₁ s₂ : SchemeTowerOver X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  iso_zero_commutes : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  iso_map_commutes : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  comap_center_eq : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def SchemeTowerOver.SchemeTowerIso_1.local_top_pullback_iso {X : Scheme.{u}} {s₁ s₂ : SchemeTowerOver X} (e : s₁.SchemeTowerIso_1 s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem center_comap_refl {X : Scheme.{u}} (s : SchemeTowerOver X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def SchemeTowerOver.tower_iso_refl {X : Scheme.{u}} (s : SchemeTowerOver X) : s.SchemeTowerIso_1 s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  iso_zero_commutes := by rw [Iso.refl_hom, Category.id_comp]
  iso_map_commutes := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  comap_center_eq := fun i _ => center_comap_refl s i

structure SchemeTowerOver.SchemeTowerIso {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : SchemeTowerOver Y₁) (t₂ : SchemeTowerOver Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  iso_zero_commutes : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  iso_map_commutes : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  comap_center_eq : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def SchemeTowerOver.SchemeTowerIso_1.tower_iso_over_refl {X : Scheme.{u}} {s₁ s₂ : SchemeTowerOver X}
    (e : s₁.SchemeTowerIso_1 s₂) : SchemeTowerOver.SchemeTowerIso (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  iso_zero_commutes := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.iso_zero_commutes
  iso_map_commutes := e.iso_map_commutes
  comap_center_eq := e.comap_center_eq

private theorem transform_ideal_sheaves_nil {X : Scheme.{u}} :
    SchemeOverField.transform_ideal_sheaves ([] : List X.IdealSheafData) = [] := rfl

private theorem transform_ideal_sheaves_cons_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeOverField.transform_ideal_sheaves ((⊤ : X.IdealSheafData) :: L)
      = SchemeOverField.transform_ideal_sheaves L := by
  simp [SchemeOverField.transform_ideal_sheaves]

private theorem transform_ideal_sheaves_cons {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    SchemeOverField.transform_ideal_sheaves (D :: L) = D :: SchemeOverField.transform_ideal_sheaves L := by
  simp [SchemeOverField.transform_ideal_sheaves, h]

private theorem transform_singleton_of_ne_top {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    SchemeOverField.transform_ideal_sheaves [D] = [D] := by
  rw [transform_ideal_sheaves_cons h, transform_ideal_sheaves_nil]

theorem SchemeOverField.boundary_last_eq_of_prefix_relation {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : SchemeOverField.boundary_list_relation (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    SchemeOverField.boundary_list_relation (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, SchemeOverField.transform_ideal_sheaves_append, SchemeOverField.transform_ideal_sheaves_append,
    transform_singleton_of_ne_top h₁, transform_singleton_of_ne_top h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [SchemeOverField.boundary_relation_iff_transform_eq]
    exact hA
  · simpa using hB

theorem SchemeOverField.empty_boundary_relation_prefix {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ SchemeOverField.boundary_list_relation ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro h_loc_5482
  rw [SchemeOverField.boundary_relation_iff_transform_eq] at h_loc_5482
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, SchemeOverField.transform_ideal_sheaves_append, transform_singleton_of_ne_top h,
    transform_ideal_sheaves_nil] at h_loc_5482
  have hlen := congrArg List.length h_loc_5482
  simp [List.length_append] at hlen

end SchemeGeometry_7

end
