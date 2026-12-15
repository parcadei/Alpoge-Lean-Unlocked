import Mathlib
import R.ExistsCommonNumberField_M94334
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.NotMemSupportOfRestrictEqTop_M78761
import R.TransformPullbackCompatibility_M83154
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem ker_le_of_factorization {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h
  exact Scheme.Hom.le_ker_comp e g

theorem comap_transform_of_iso {X X₁ X₁' : Scheme.{u}} (π : X₁ ⟶ X)
    (f : X₁' ≅ X₁) (Z D : X.IdealSheafData) (h_arg_14398 : ideal_sheaf_condition_3 (Z.comap π))
    [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    [QuasiCompact (ideal_subscheme_inclusion (f.hom ≫ π) Z D)] :
    (transform_ideal_sheaf π Z D).comap f.hom = transform_ideal_sheaf (f.hom ≫ π) Z D := by
  have h_loc_15115 : transform_ideal_sheaf (f.hom ≫ π) Z D
      = transform_ideal_sheaf f.hom (Z.comap π) (D.comap π) :=
    transform_congr_of_comap (f.hom ≫ π) f.hom Z D (Z.comap π) (D.comap π)
      (by rw [Scheme.IdealSheafData.comap_comp])
      (by rw [Scheme.IdealSheafData.comap_comp])
  obtain ⟨m₀, hiso, hm₀⟩ :=
    Scheme.IdealSheafData.exists_comap_subscheme_iso f.hom (D.comap π)
  have := hiso
  have hsupp : ((Z.comap π).comap f.hom).support.compl
      = f.hom ⁻¹ᵁ (Z.comap π).support.compl := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : m₀ ⁻¹ᵁ comap_subscheme_open π Z D
      = ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ (f.hom ⁻¹ᵁ (Z.comap π).support.compl) :=
    congrArg (fun w => w ⁻¹ᵁ (Z.comap π).support.compl) hm₀
  have hV' : comap_subscheme_open f.hom (Z.comap π) (D.comap π)
      = m₀ ⁻¹ᵁ comap_subscheme_open π Z D := by
    rw [h1]
    exact congrArg (fun W => ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ W) hsupp
  have h_loc_7560 : m₀ ≫ ((D.comap π).subschemeι ≫ inv f.hom)
      = ((D.comap π).comap f.hom).subschemeι := by
    rw [← Category.assoc, hm₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have h_loc_14573 : inv m₀ ≫ ((D.comap π).comap f.hom).subschemeι
      = (D.comap π).subschemeι ≫ inv f.hom := by
    rw [IsIso.inv_comp_eq, h_loc_7560]
  have h_loc_18605 : comap_subscheme_open π Z D
      ≤ inv m₀ ⁻¹ᵁ comap_subscheme_open f.hom (Z.comap π) (D.comap π) := by
    rw [hV']
    have h3 : inv m₀ ⁻¹ᵁ (m₀ ⁻¹ᵁ comap_subscheme_open π Z D)
        = (inv m₀ ≫ m₀) ⁻¹ᵁ comap_subscheme_open π Z D := rfl
    rw [h3, IsIso.inv_hom_id]
    simp
  have h_loc_16669 : (Scheme.Hom.resLE m₀ (comap_subscheme_open π Z D)
        (comap_subscheme_open f.hom (Z.comap π) (D.comap π)) (le_of_eq hV'))
      ≫ (ideal_subscheme_inclusion π Z D ≫ inv f.hom)
      = ideal_subscheme_inclusion f.hom (Z.comap π) (D.comap π) := by
    rw [subscheme_inclusion_eq_comp π Z D,
      subscheme_inclusion_eq_comp f.hom (Z.comap π) (D.comap π),
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc, h_loc_7560]
  have h_mem_526 : (Scheme.Hom.resLE (inv m₀)
        (comap_subscheme_open f.hom (Z.comap π) (D.comap π))
        (comap_subscheme_open π Z D) h_loc_18605)
      ≫ ideal_subscheme_inclusion f.hom (Z.comap π) (D.comap π)
      = ideal_subscheme_inclusion π Z D ≫ inv f.hom := by
    rw [subscheme_inclusion_eq_comp f.hom (Z.comap π) (D.comap π),
      subscheme_inclusion_eq_comp π Z D, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, h_loc_14573, Category.assoc]
  have hcomp : (ideal_subscheme_inclusion π Z D ≫ inv f.hom) ≫ f.hom
      = ideal_subscheme_inclusion π Z D := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : QuasiCompact (ideal_subscheme_inclusion π Z D ≫ inv f.hom) := inferInstance
  have : QuasiCompact ((ideal_subscheme_inclusion π Z D ≫ inv f.hom) ≫ f.hom) := by
    rw [hcomp]
    infer_instance
  have hL := comap_kernel_comp_open_immersion
    (ideal_subscheme_inclusion π Z D ≫ inv f.hom) f.hom
  rw [hcomp] at hL
  rw [h_loc_15115, transform_eq_kernel_1 π Z D, hL,
    transform_eq_kernel_1 f.hom (Z.comap π) (D.comap π)]
  exact le_antisymm (ker_le_of_factorization _ _ _ h_loc_16669) (ker_le_of_factorization _ _ _ h_mem_526)

theorem closed_immersion_transform_compatibility {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (exists_det_difference_representation : Scheme.Hom.ker ι₁ = transform_ideal_sheaf π Z (Scheme.Hom.ker ι)) :
    ∃ (e : S ≅ (Scheme.Hom.ker ι).subscheme)
      (e₁ : S₁ ≅ (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subscheme),
      e.hom ≫ (Scheme.Hom.ker ι).subschemeι = ι ∧
        e₁.hom ≫ (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ ∧
        e₁.hom ≫ transform_subscheme_morphism π Z (Scheme.Hom.ker ι) = ρ ≫ e.hom := by
  have h_loc_3057 : (Scheme.Hom.ker ι).subschemeι.ker = Scheme.Hom.ker ι :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h_mem_1543 : (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι.ker
      = transform_ideal_sheaf π Z (Scheme.Hom.ker ι) :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hu : IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_loc_3057) ≫
      (Scheme.Hom.ker ι).subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_loc_3057)) :=
    IsClosedImmersion.isIso_of_ker_eq ι (Scheme.Hom.ker ι).subschemeι _ hu h_loc_3057.symm
  have hu₁ : IsClosedImmersion.lift (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι ι₁
        (le_of_eq (h_mem_1543.trans exists_det_difference_representation.symm)) ≫
      (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_mem_1543.trans exists_det_difference_representation.symm))) :=
    IsClosedImmersion.isIso_of_ker_eq ι₁ (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι _
      hu₁ (exists_det_difference_representation.trans h_mem_1543.symm)
  refine ⟨asIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq h_loc_3057)),
    asIso (IsClosedImmersion.lift (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_mem_1543.trans exists_det_difference_representation.symm))), hu, hu₁, ?_⟩
  rw [← cancel_mono (Scheme.Hom.ker ι).subschemeι, Category.assoc,
    transform_map_comp_subscheme π Z (Scheme.Hom.ker ι), ← Category.assoc]
  simp only [asIso_hom]
  rw [hu₁, Category.assoc, hu, hsq]

theorem transform_restrict_closed_immersion {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (exists_det_difference_representation : Scheme.Hom.ker ι₁ = transform_ideal_sheaf π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z (Scheme.Hom.ker ι :: E))
    (h_mem_1333 : Scheme.Hom.ker ι ≤ Z) (hπ : ideal_morphism_condition π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (transform_ideal_sheaf π Z D).comap ι₁ =
      transform_ideal_sheaf ρ (Z.comap ι) (D.comap ι) := by
  obtain ⟨e, e₁, he, he₁, hcomm⟩ :=
    closed_immersion_transform_compatibility π Z ι ι₁ ρ hsq exists_det_difference_representation
  have : IsLocallyNoetherian (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subscheme :=
    locally_noetherian_subscheme_1 _
  have hq := transform_subscheme_condition π Z (Scheme.Hom.ker ι) hπ
  have h_le_4222 : (e₁.hom ≫ transform_subscheme_morphism π Z (Scheme.Hom.ker ι)) ≫
      (Scheme.Hom.ker ι).subschemeι = ρ ≫ ι := by
    rw [Category.assoc, transform_map_comp_subscheme, ← Category.assoc, he₁, hsq]
  have h_loc_3471 := boundary_resolution_transform p π Z (Scheme.Hom.ker ι) E h_loc_23664 h_mem_1333 hπ D hD
  have h1 : (transform_ideal_sheaf π Z D).comap ι₁
      = ((transform_ideal_sheaf π Z D).comap
          (transform_ideal_sheaf π Z (Scheme.Hom.ker ι)).subschemeι).comap e₁.hom := by
    rw [← he₁, Scheme.IdealSheafData.comap_comp]
  rw [h1, h_loc_3471, comap_transform_of_iso
    (transform_subscheme_morphism π Z (Scheme.Hom.ker ι)) e₁ (Z.comap (Scheme.Hom.ker ι).subschemeι)
    (D.comap (Scheme.Hom.ker ι).subschemeι) hq.1]
  refine transform_congr_of_comap _ ρ _ _ _ _ ?_ ?_
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_le_4222]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_le_4222]

theorem comap_pullback_ideal_of_square {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S) (hsq : ι₁ ≫ π = ρ ≫ ι)
    (Z : X.IdealSheafData) :
    (pullback_ideal_sheaf π Z).comap ι₁ = pullback_ideal_sheaf ρ (Z.comap ι) := by
  rw [ideal_sheaf_pullback_eq_comap, ideal_sheaf_pullback_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem transform_closed_immersion_compatibility {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (exists_det_difference_representation : Scheme.Hom.ker ι₁ = transform_ideal_sheaf π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z (Scheme.Hom.ker ι :: E))
    (h_mem_1333 : Scheme.Hom.ker ι ≤ Z) (hπ : ideal_morphism_condition π Z) :
    (List.map (transform_ideal_sheaf π Z) E ++ [pullback_ideal_sheaf π Z]).map
        (fun A => A.comap ι₁) =
      List.map (transform_ideal_sheaf ρ (Z.comap ι)) (List.map (fun D => D.comap ι) E) ++
        [pullback_ideal_sheaf ρ (Z.comap ι)] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left ?_
    intro D hD
    exact transform_restrict_closed_immersion p π Z ι ι₁ ρ hsq exists_det_difference_representation E h_loc_23664 h_mem_1333 hπ D hD
  · rw [comap_pullback_ideal_of_square π ι ι₁ ρ hsq Z]

end SchemeGeometry_7

end
