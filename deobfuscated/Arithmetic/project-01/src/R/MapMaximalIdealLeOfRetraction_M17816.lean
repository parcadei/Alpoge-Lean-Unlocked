import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ComapSupportComplementEqTop_M17303
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.LeIdealOrderIff_M13793
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem map_maximal_ideal_le_of_retraction {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (g : S →+* R) (hgf : g.comp f = RingHom.id R) :
    Ideal.map f (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply hx
  have h3 : g (f x) = x := by
    rw [← RingHom.comp_apply, hgf, RingHom.id_apply]
  have h2 := hu.map g
  rwa [h3] at h2

theorem ideal_order_map_of_inverse {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : g.comp f = RingHom.id R) (hfg : f.comp g = RingHom.id S) (I : Ideal R) :
    ideal_order_1 (Ideal.map f I) = ideal_order_1 I := by
  have hf := map_maximal_ideal_le_of_retraction f g hgf
  have hg := map_maximal_ideal_le_of_retraction g f hfg
  have h1 := ideal_order_le_map f hf I
  have h3 := ideal_order_le_map g hg (Ideal.map f I)
  rw [Ideal.map_map, hgf, Ideal.map_id] at h3
  exact le_antisymm h3 h1

theorem order_comap_of_stalk_iso {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (x : X) [IsIso (f.stalkMap x)] :
    ideal_order_at (J.comap f) x = ideal_order_at J (f.base x) := by
  have hgf : ((inv (f.stalkMap x)).hom).comp ((f.stalkMap x).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  have hfg : ((f.stalkMap x).hom).comp ((inv (f.stalkMap x)).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  simp only [ideal_order_equals_stalk_order]
  rw [stalk_comap_eq_map]
  exact ideal_order_map_of_inverse _ _ hgf hfg _

theorem stalk_iso_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : ideal_morphism_condition π Z) (x : X₁) (hx : π.base x ∉ Z.support) :
    IsIso (π.stalkMap x) := by
  have h1 := h.exists_algebraically_closed_lift Z.support.compl
  rw [comap_support_complement_eq_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.is_iso_of_top_ideal
  have h_loc_16264 : IsOpenImmersion (π ∣_ Z.support.compl) := IsOpenImmersion.of_isIso _
  have hxV : x ∈ π ⁻¹ᵁ Z.support.compl := hx
  let y : ↥((π ⁻¹ᵁ Z.support.compl).toScheme) := ⟨x, hxV⟩
  have det_eq_weight_two_minor : IsIso ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := inferInstance
  have h_loc_9873 : IsOpenImmersion
      ((π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl) := inferInstance
  have hB : IsIso (((π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl).stalkMap y) :=
    inferInstance
  have hcomp : Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π
      = (π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl :=
    (morphismRestrict_ι π Z.support.compl).symm
  have hA : IsIso ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π).stalkMap y) := by
    rw [hcomp]
    exact hB
  have e2 : (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π).stalkMap y
      = π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
        ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y := Scheme.Hom.stalkMap_comp _ _ _
  have hC : IsIso (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
      ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := by
    rw [e2] at hA
    exact hA
  have hr : π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
      = (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
          ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y)
        ≫ inv ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hfin : IsIso (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)) := by
    rw [hr]
    infer_instance
  exact hfin

namespace LocalIdealSheaf

theorem transform_of_center_subset_order_locus {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : ideal_morphism_condition π Z) (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData)
    (μ : ℕ) (hA : pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π)
    (int_109 : (Z.support : Set ↥X) ⊆ order_at_least_locus A μ) :
    order_at_least_locus A₁ μ ⊆ (⇑π.base) ⁻¹' order_at_least_locus A μ := by
  intro x hx
  by_cases h_loc_21712 : π.base x ∈ Z.support
  · exact int_109 h_loc_21712
  · have := stalk_iso_off_center π Z hπ x h_loc_21712
    have hle : ideal_sheaf_stalk (A.comap π) x ≤ ideal_sheaf_stalk A₁ x := by
      rw [← hA, ideal_sheaf_stalk_mul]
      exact le_trans Ideal.mul_le_inf inf_le_right
    have h2 : ideal_order_at A₁ x ≤ ideal_order_at (A.comap π) x := ideal_order_antitone hle
    have h3 : ideal_order_at (A.comap π) x = ideal_order_at A (π.base x) :=
      order_comap_of_stalk_iso π A x
    show (μ : ℕ∞) ≤ ideal_order_at A (π.base x)
    calc (μ : ℕ∞) ≤ ideal_order_at A₁ x := hx
      _ ≤ ideal_order_at (A.comap π) x := h2
      _ = ideal_order_at A (π.base x) := h3

end LocalIdealSheaf

end SchemeGeometry_7
