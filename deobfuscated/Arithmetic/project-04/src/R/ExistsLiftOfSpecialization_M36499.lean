import Mathlib
import R.LiftUnique_M92452
import R.ComapSupportComplementEqTop_M17303
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem exists_component_of_maximal_irreducible {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (A : Set α) (hA : IsClosed A) (C : Set α)
    (hC : IsIrreducible C) (hCA : C ⊆ A)
    (hmax : ∀ C' : Set α, IsIrreducible C' → C ⊆ C' → C' ⊆ A → C' = C) :
    ∃ O : Set α, IsOpen O ∧ (O ∩ A).Nonempty ∧ O ∩ A ⊆ C := by
  classical
  obtain ⟨S, hirr, hsup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible
      (⟨A, hA⟩ : TopologicalSpace.Closeds α)
  have hcoe : ∀ S' : Finset (TopologicalSpace.Closeds α),
      ((S'.sup id : TopologicalSpace.Closeds α) : Set α) = ⋃ k ∈ S', (k : Set α) := by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · simp
    · intro a S'' _ ih
      simp [Finset.sup_insert, ih]
  have hA' : A = ⋃ k ∈ S, (k : Set α) :=
    (congrArg (fun s : TopologicalSpace.Closeds α => (s : Set α)) hsup).trans (hcoe S)
  obtain ⟨T, h_arg_14208⟩ : ∃ T : Finset (TopologicalSpace.Closeds α),
      T = S.filter (fun k : TopologicalSpace.Closeds α => ¬ ((k : Set α) ⊆ C)) := ⟨_, rfl⟩
  have h_mem_2350 : ∀ k : TopologicalSpace.Closeds α,
      k ∈ T ↔ k ∈ S ∧ ¬ ((k : Set α) ⊆ C) := by
    intro k
    rw [h_arg_14208]
    exact Finset.mem_filter
  have h_mem_910 : IsClosed (⋃ k ∈ T, (k : Set α)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun k _ => k.2)
  refine ⟨(⋃ k ∈ T, (k : Set α))ᶜ, h_mem_910.isOpen_compl, ?_, ?_⟩
  · by_contra hemp
    have h_subset_55 : A ⊆ ⋃ k ∈ T, (k : Set α) := by
      intro z hz
      by_contra hz'
      exact hemp ⟨z, hz', hz⟩
    obtain ⟨s, h_loc_23778, hCs⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp hC
        (T.image fun k : TopologicalSpace.Closeds α => (k : Set α))
        (by
          intro z hz
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
          exact k.2)
        (by
          refine hCA.trans (h_subset_55.trans ?_)
          intro z hz
          obtain ⟨k, hk, integral_linear_independence⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sUnion.mpr
            ⟨(k : Set α), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), integral_linear_independence⟩)
    obtain ⟨k, h_mem_1543, rfl⟩ := Finset.mem_image.mp h_loc_23778
    have h_mem_802 : k ∈ S := ((h_mem_2350 k).mp h_mem_1543).1
    have h_loc_24641 : (k : Set α) ⊆ A := by
      rw [hA']
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨k, h_mem_802, hz⟩
    exact ((h_mem_2350 k).mp h_mem_1543).2 (le_of_eq (hmax (k : Set α) (hirr ⟨k, h_mem_802⟩) hCs h_loc_24641))
  · rintro z ⟨h_mem_1253, h_analytic_18⟩
    rw [hA'] at h_analytic_18
    obtain ⟨k, h_mem_802, integral_linear_independence⟩ := Set.mem_iUnion₂.mp h_analytic_18
    by_cases hk : (k : Set α) ⊆ C
    · exact hk integral_linear_independence
    · exact absurd (Set.mem_iUnion₂.mpr ⟨k, (h_mem_2350 k).mpr ⟨h_mem_802, hk⟩, integral_linear_independence⟩) h_mem_1253

theorem subtype_equiv_fiber_unique {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : α → Prop) (q : β → Prop) (f : α → β) (e : {x : α // p x} ≃ₜ {y : β // q y})
    (he : ∀ x : {x : α // p x}, ((e x : β)) = f (x : α))
    (ξ : β) (hξ : q ξ) (y : α) (hy : p y) (hs : f y ∈ closure ({ξ} : Set β)) :
    ∃ x : α, p x ∧ f x = ξ ∧ y ∈ closure ({x} : Set α) := by
  refine ⟨((e.symm ⟨ξ, hξ⟩ : {x : α // p x}) : α), (e.symm ⟨ξ, hξ⟩).2, ?_, ?_⟩
  · have h1 := he (e.symm ⟨ξ, hξ⟩)
    rw [← h1]
    simp
  · have h2 : ((e ⟨y, hy⟩ : {z : β // q z}) : β) ∈ closure ({ξ} : Set β) := by
      rw [he ⟨y, hy⟩]
      exact hs
    have h3 : (e ⟨y, hy⟩) ∈ closure ({(⟨ξ, hξ⟩ : {z : β // q z})} : Set {z : β // q z}) := by
      rw [closure_subtype, Set.image_singleton]
      exact h2
    have h4 := Set.mem_image_of_mem (⇑e.symm) h3
    rw [e.symm.image_closure, Set.image_singleton, Homeomorph.symm_apply_apply] at h4
    have h5 := closure_subtype.mp h4
    rwa [Set.image_singleton] at h5

theorem exists_lift_of_specialization {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : ideal_morphism_condition π Z) (ξ : ↥X) (hξ : ξ ∉ Z.support)
    (y : ↥X') (hy : π y ∉ Z.support) (hs : π y ∈ closure ({ξ} : Set ↥X)) :
    ∃ x : ↥X', π x = ξ ∧ y ∈ closure ({x} : Set ↥X') := by
  have h1 := h.exists_algebraically_closed_lift Z.support.compl
  rw [comap_support_complement_eq_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.is_iso_of_top_ideal
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have h_loc_11991 : ξ ∈ Z.support.compl := hξ
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  obtain ⟨x, -, hx1, hx2⟩ :=
    subtype_equiv_fiber_unique (fun a : ↥X' => a ∈ (π ⁻¹ᵁ Z.support.compl))
      (fun b : ↥X => b ∈ Z.support.compl) (fun a => (⇑π.base) a) e he ξ h_loc_11991 y hy' hs
  exact ⟨x, hx1, hx2⟩

theorem injective_off_center {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : ideal_morphism_condition π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.exists_algebraically_closed_lift Z.support.compl
  rw [comap_support_complement_eq_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.is_iso_of_top_ideal
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)

theorem not_mem_pullback_support {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (y : ↥X') (hy : π y ∉ Z.support) :
    y ∉ (pullback_ideal_sheaf π Z).support := by
  have h1 : (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X')
      = ⇑π.base ⁻¹' ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  intro hmem
  have h_loc_11548 : y ∈ (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := hmem
  rw [h1] at h_loc_11548
  exact hy h_loc_11548

theorem boundary_resolution_induction :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.structure_morphism_to_spec) →
        boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              scheme_subset_condition C' (↑(transform_ideal_sheaf π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (pullback_ideal_sheaf π Z).support ∧
                scheme_subset_condition C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z h_arg_3176 h_arg_10478 X' π hπ D h_arg_7859 C' hC'
  have h_loc_13960 : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian_of_ideal_morphism
  have h_loc_1651 : AlgebraicGeometry.IsNoetherian X' := noetherian_of_ideal_morphism hπ
  have h_loc_5720 : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have h_loc_14833 : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨h_arg_5611, h_arg_2585, h_arg_4303⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have h_loc_2178 : IsClosed (↑(transform_ideal_sheaf π Z D).support : Set ↥X') :=
    (transform_ideal_sheaf π Z D).support.2
  have h_loc_12097 : (↑(transform_ideal_sheaf π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    support_transform_eq_closure_1 π Z D
  have h_loc_24680 : IsClosed C' := by
    have h1 : closure C' = C' :=
      h_arg_4303 (closure C') h_arg_5611.closure subset_closure
        (h_loc_2178.closure_subset_iff.mpr h_arg_2585)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober h_arg_5611 h_loc_24680
  have h_loc_19009 : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, h_loc_10684, h_ne_79, h_loc_23149⟩ :=
    exists_component_of_maximal_irreducible (↑(transform_ideal_sheaf π Z D).support : Set ↥X')
      h_loc_2178 C' h_arg_5611 h_arg_2585 h_arg_4303
  obtain ⟨w, h_loc_8144, h_loc_23872⟩ := h_ne_79
  have h_lt_62 : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← h_loc_12097]; exact h_loc_23872
  obtain ⟨a, h_mem_745, h_le_6884⟩ := mem_closure_iff.mp h_lt_62 O h_loc_10684 h_loc_8144
  have h_le_5006 : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := h_le_6884
  have haS : a ∈ (↑(transform_ideal_sheaf π Z D).support : Set ↥X') := by
    rw [h_loc_12097]
    exact subset_closure h_le_6884
  have h_mem_1047 : a ∈ C' := h_loc_23149 ⟨h_mem_745, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have h_subset_92 : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := h_le_5006.2
  have h_mem_1398 : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [h_loc_19009]; exact h_mem_1047
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen h_subset_92
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have h_loc_1417 : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := h_mem_1398
  have h_mem_667 : η' ∈ (↑(transform_ideal_sheaf π Z D).support : Set ↥X') := by
    refine h_arg_2585 ?_
    rw [← h_loc_19009]
    exact subset_closure rfl
  have h_mem_284 : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← h_loc_12097]; exact h_mem_667
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have h_loc_18062 : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have h_subset_78 : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_284) D.support.2
  have h_le_3171 : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ h_arg_12301 h_arg_11795 h_le_1395
    obtain ⟨ξ, h_loc_6534⟩ := QuasiSober.sober h_arg_12301.closure isClosed_closure
    have h_loc_22405 : closure ({ξ} : Set ↥T.scheme) = closure C₂ := h_loc_6534
    have h_mem_640 : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← h_loc_22405]; exact subset_closure rfl
      exact (closure_minimal h_le_1395 D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [h_loc_22405]
      exact subset_closure (h_arg_11795 (subset_closure rfl))
    have h_mem_920 : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact h_loc_1417 ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      exists_lift_of_specialization π Z hπ ξ h_mem_920 η' h_loc_1417 hspec
    have h_loc_3325 : (⇑π.base) x = ξ := hx1
    have h_loc_23743 : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [h_loc_3325]
      exact ⟨h_mem_640, h_mem_920⟩
    have hxS : x ∈ (↑(transform_ideal_sheaf π Z D).support : Set ↥X') := by
      rw [h_loc_12097]
      exact subset_closure h_loc_23743
    have h_loc_12036 : closure ({x} : Set ↥X') ⊆ (↑(transform_ideal_sheaf π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) h_loc_2178
    have h_loc_20309 : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← h_loc_19009]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      h_arg_4303 (closure ({x} : Set ↥X')) isIrreducible_singleton.closure h_loc_20309 h_loc_12036
    have h_mem_794 : x ∈ closure ({η'} : Set ↥X') := by
      rw [h_loc_19009, ← heq]
      exact subset_closure rfl
    have h_loc_2541 : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, h_mem_794, rfl⟩
    rw [Set.image_singleton] at h_loc_2541
    have h_mem_934 : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← h_loc_3325]; exact h_loc_2541
    refine Set.Subset.antisymm ?_ h_arg_11795
    refine subset_trans subset_closure ?_
    rw [← h_loc_22405]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_934) isClosed_closure
  have hcomp : scheme_subset_condition (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨h_loc_18062, h_subset_78, h_le_3171⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), h_loc_19009.symm,
    not_mem_pullback_support π Z η' h_loc_1417, hcomp, ?_, rfl⟩
  intro hsub
  exact h_loc_1417 (hsub (subset_closure rfl))

end SchemeGeometry_7

end
