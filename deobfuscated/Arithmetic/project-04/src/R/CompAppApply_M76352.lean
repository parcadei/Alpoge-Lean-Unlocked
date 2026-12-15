import Mathlib
import R.IterateIdealSucc_M70167
import R.OpenLePreimageTop_M26590
import R.IterateIdealSheafAffine_M74765
import R.MapRelativeTransformLe_M65279

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

private theorem comp_app_apply {X Y Z : Scheme.{u}} (u : X ⟶ Y) (q : Y ⟶ Z) (U : Z.Opens)
    (a : Γ(Z, U)) : ((u ≫ q).app U).hom a = (u.app (q ⁻¹ᵁ U)).hom ((q.app U).hom a) := by
  have h : (u ≫ q).app U = q.app U ≫ u.app (q ⁻¹ᵁ U) := Scheme.Hom.comp_app u q U
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

private theorem ideal_le_of_affine_sections {S X : Scheme.{u}} (ι : S ⟶ X) [IsAffineHom ι]
    (L : X.IdealSheafData) (D : S.IdealSheafData)
    (h : ∀ U : X.affineOpens, Ideal.map (ι.app (U : X.Opens)).hom (L.ideal U)
        ≤ D.ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩) :
    L.comap ι ≤ D := by
  have key : ∀ (U : X.affineOpens), L.ideal U
      ≤ RingHom.ker ((D.subschemeι ≫ ι).app (U : X.Opens)).hom := by
    intro U a ha
    have h1 := h U (Ideal.mem_map_of_mem _ ha)
    have h2 : (Scheme.Hom.ker D.subschemeι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩
        = RingHom.ker (D.subschemeι.app (ι ⁻¹ᵁ (U : X.Opens))).hom := by
      rw [Scheme.Hom.ker_apply]
    rw [Scheme.IdealSheafData.ker_subschemeι] at h2
    rw [h2] at h1
    refine RingHom.mem_ker.mpr ?_
    rw [comp_app_apply]
    exact RingHom.mem_ker.mp h1
  have hle : L ≤ Scheme.Hom.ker (D.subschemeι ≫ ι) := by
    unfold Scheme.Hom.ker
    exact Scheme.IdealSheafData.le_ofIdeals_iff.mpr key
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
  exact hle

private theorem iterate_ideal_operation_mono (k : Type u) [CommRing k] {T : Type u} [CommRing T]
    [Algebra k T] (r : ℕ) {I J : Ideal T} (h : I ≤ J) :
    iterate_ideal_operation k r I ≤ iterate_ideal_operation k r J := by
  induction r with
  | zero => exact h
  | succ r ih =>
      rw [iterate_ideal_succ, iterate_ideal_succ]
      exact relative_ideal_transform_monotone k ih

private theorem base_sections_restrict (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) :
    (ι.app U).hom.comp (base_to_sections_map_1 k p U) = base_to_sections_map_1 k (ι ≫ p) (ι ⁻¹ᵁ U) := by
  have happ : ι.appLE U (ι ⁻¹ᵁ U) le_rfl = ι.app U := Scheme.Hom.appLE_eq_app ι
  have hc : p.appLE ⊤ U (open_le_preimage_top k p U) ≫ ι.appLE U (ι ⁻¹ᵁ U) le_rfl
      = (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (open_le_preimage_top k (ι ≫ p) (ι ⁻¹ᵁ U)) :=
    Scheme.Hom.appLE_comp_appLE ι p ⊤ U (ι ⁻¹ᵁ U) (open_le_preimage_top k p U) le_rfl
  have h_loc_13633 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_le_preimage_top k p U))
        ≫ ι.app U
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
        ≫ (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (open_le_preimage_top k (ι ≫ p) (ι ⁻¹ᵁ U)) := by
    rw [Category.assoc, ← happ, hc]
  rw [sections_map_eq k p U, sections_map_eq k (ι ≫ p) (ι ⁻¹ᵁ U)]
  exact congrArg CommRingCat.Hom.hom h_loc_13633

private theorem base_sections_restrict_apply (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) (a : k) :
    (ι.app U).hom (base_to_sections_map_1 k p U a) = base_to_sections_map_1 k (ι ≫ p) (ι ⁻¹ᵁ U) a :=
  DFunLike.congr_fun (base_sections_restrict k p ι U) a

private theorem iterate_ideal_restriction_sections
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) (U : X.affineOpens) :
    Ideal.map (ι.app (U : X.Opens)).hom ((iterate_ideal_sheaf k p ι.ker r A).ideal U)
      ≤ (iterate_ideal_sheaf_1 k (ι ≫ p) r (A.comap ι)).ideal
          ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
  have hcomm : ∀ a : k,
      (ι.app (U : X.Opens)).hom
          (@algebraMap k _ _ _ (sections_algebra k p (U : X.Opens)) a)
        = @algebraMap k _ _ _ (sections_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) a := by
    intro a
    have e1 : @algebraMap k _ _ _ (sections_algebra k p (U : X.Opens))
        = base_to_sections_map_1 k p (U : X.Opens) :=
      algebra_map_sections_eq k p (U : X.Opens)
    have e2 : @algebraMap k _ _ _ (sections_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
        = base_to_sections_map_1 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)) :=
      algebra_map_sections_eq k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))
    rw [e1, e2]
    exact base_sections_restrict_apply k p ι (U : X.Opens) a
  have h_loc_6279 : ∀ (V : S.affineOpens) (e : (V : S.Opens) ≤ ι ⁻¹ᵁ (U : X.Opens)),
      Ideal.map (ι.appLE (U : X.Opens) (V : S.Opens) e).hom (A.ideal U)
        ≤ (A.comap ι).ideal V := by
    intro V e
    apply Scheme.IdealSheafData.map_sections_le_comap
  have is_unit_of_matrix_base_change : Ideal.map (ι.app (U : X.Opens)).hom (A.ideal U)
      ≤ (A.comap ι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact h_loc_6279 ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ le_rfl
  have halg := @map_iterated_transform_le_of_eq_kernel k _ _ _ _ _
      (sections_algebra k p (U : X.Opens))
      (sections_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
      (@AlgHom.mk k _ _ _ _ _ (sections_algebra k p (U : X.Opens))
        (sections_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) (ι.app (U : X.Opens)).hom hcomm)
      (Scheme.Hom.app_surjective ι (U : X.Opens) U.2) _ rfl r (A.ideal U)
  rw [iterate_ideal_sheaf_affine, Scheme.Hom.ker_apply, iterate_ideal_sheaf_apply]
  refine le_trans halg ?_
  exact @iterate_ideal_operation_mono k _ _ _ (sections_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) r _ _
    is_unit_of_matrix_base_change

private theorem iterate_ideal_restrict
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (iterate_ideal_sheaf k p ι.ker r A).comap ι
      ≤ iterate_ideal_sheaf_1 k (ι ≫ p) r (A.comap ι) :=
  ideal_le_of_affine_sections ι (iterate_ideal_sheaf k p ι.ker r A)
    (iterate_ideal_sheaf_1 k (ι ≫ p) r (A.comap ι))
    (iterate_ideal_restriction_sections k p ι A r)

theorem closed_immersion_ideal_order
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (iterate_ideal_sheaf k p ι.ker r A).comap ι
      ≤ iterate_ideal_sheaf_1 k (ι ≫ p) r (A.comap ι) :=
  iterate_ideal_restrict k p ι A r

theorem closed_immersion_ideal_comparison
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) :
    (relative_ideal_transform k p ι.ker A).comap ι ≤ relative_differential_ideal k (ι ≫ p) (A.comap ι) := by
  have h := closed_immersion_ideal_order k p ι A 1
  rwa [iterate_ideal_sheaf_one_1, iterate_ideal_sheaf_one] at h

end SchemeGeometry_7
