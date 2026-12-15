import Mathlib
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence

variable {X : Scheme.{u}}

private theorem foldr_mul_of_fn_eq_prod {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem comap_mem_closure {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have bounded_field_representation_one : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [bounded_field_representation_one]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul]
      exact mul_mem iha ihb

private theorem comap_image_eq_range_get (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, h_loc_24041⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [h_loc_24041]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem exists_local_boundary_powers (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    marked_ideal_condition_at E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem locally_monomial_iff (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    marked_ideal_condition_at E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [exists_local_boundary_powers]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [comap_image_eq_range_get, ha, foldr_mul_of_fn_eq_prod, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [comap_image_eq_range_get, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [foldr_mul_of_fn_eq_prod, ha]

theorem marked_ideal_condition_at.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : marked_ideal_condition_at E M x) :
    marked_ideal_condition_at E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (locally_monomial_iff E M x).mp hM
  refine (locally_monomial_iff E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, h_le_1648⟩ := hw
  have h_loc_19876 : D.comap U.ι = w := h_le_1648
  subst h_loc_19876
  by_cases h_loc_309 : D = ⊤
  · have bounded_field_representation_one : D.comap U.ι = 1 := by
      simp [h_loc_309, Scheme.IdealSheafData.one_eq_top]
    rw [bounded_field_representation_one]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD h_loc_309, rfl⟩

theorem marked_ideal_condition_at.local_monomial_congr {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : marked_ideal_condition_at E M x) :
    marked_ideal_condition_at E' M x :=
  hM.mono fun D hD eva_108 => (((Set.ext_iff.mp h) D).mp ⟨hD, eva_108⟩).1

theorem marked_ideal_condition_at.boundary_condition_of_relation_1 {E E' : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : marked_ideal_condition_at E M x) :
    marked_ideal_condition_at E' M x :=
  hM.local_monomial_congr h.boundary_nontrivial_set_eq

theorem local_boundary_condition_congr {E E' : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation E E') (M : X.IdealSheafData) (x : ↥X) :
    marked_ideal_condition_at E M x ↔ marked_ideal_condition_at E' M x :=
  ⟨fun hM => hM.boundary_condition_of_relation_1 h, fun hM => hM.boundary_condition_of_relation_1 h.symm⟩

theorem gap_basis_with_boundary (hG : BoundaryIntersectionBounds.{u})
    (T : SchemeOverField.{u}) (hT : IsBoundaryCompatibleGapBasis T)
    (E' : List T.scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation T.boundary E') :
    IsBoundaryCompatibleGapBasis (T.with_boundary E') :=
  { valid := hG.normalized_gap_stability T hT.valid E' hE
    boundary_condition_of_order := fun x hx => (hT.boundary_condition_of_order x hx).boundary_condition_of_relation_1 hE }

theorem marked_ideal_condition_at.exi_108 {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : marked_ideal_condition_at E I (g y)) :
    marked_ideal_condition_at (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (locally_monomial_iff E I (g y)).mp h
  refine (locally_monomial_iff (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine comap_mem_closure (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end BlowupSequence

end SchemeGeometry_7

end
