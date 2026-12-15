import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IsNoetherianOfAffineSections_M62918
import R.ComponentEqOfCommonPoint_M65300
import R.SupportComapEqPreimage_M12810
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem mem_irreducible_components_iff {α : Type*}
    [TopologicalSpace α] (s : Set α) :
    s ∈ irreducibleComponents α ↔
      IsIrreducible s ∧ ∀ t : Set α, IsIrreducible t → s ⊆ t → t ⊆ s :=
  ⟨fun h => ⟨h.1, fun _ ht hst => h.2 ht hst⟩, fun h => ⟨h.1, fun t ht hst => h.2 t ht hst⟩⟩

private theorem maximal_irreducible_iff_component {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsClosedEmbedding f) {S : Set β}
    (hr : Set.range f = S) (C : Set β) :
    (IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set β, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C)
      ↔ ∃ D ∈ irreducibleComponents α, f '' D = C := by
  constructor
  · rintro ⟨hirr, hsub, hmax⟩
    have h_loc_1261 : C ⊆ Set.range f := by rw [hr]; exact hsub
    have h_loc_2541 : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset h_loc_1261
    refine ⟨f ⁻¹' C, (mem_irreducible_components_iff _).mpr ⟨?_, ?_⟩, h_loc_2541⟩
    · exact irreducible_preimage_of_embedding hf.toIsEmbedding hirr h_loc_1261
    · intro t ht h_loc_9617 x hx
      have h_irred_19 : IsIrreducible (f '' t) := ht.image f hf.continuous.continuousOn
      have h_le_350 : C ⊆ f '' t := by
        rw [← h_loc_2541]
        exact Set.image_mono h_loc_9617
      have htS : f '' t ⊆ S := by
        rw [← hr]
        exact Set.image_subset_range _ _
      have heq : f '' t = C := hmax _ h_irred_19 h_le_350 htS
      have hmem : f x ∈ C := by
        rw [← heq]
        exact ⟨x, hx, rfl⟩
      exact hmem
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨h_irred_1, h_loc_16272⟩ := (mem_irreducible_components_iff _).mp hD
    refine ⟨h_irred_1.image f hf.continuous.continuousOn, ?_, ?_⟩
    · rw [← hr]
      exact Set.image_subset_range _ _
    · intro C' hC' h_loc_2927 hS'
      have h_subset_37 : C' ⊆ Set.range f := by rw [hr]; exact hS'
      have h_irred_43 : IsIrreducible (f ⁻¹' C') :=
        irreducible_preimage_of_embedding hf.toIsEmbedding hC' h_subset_37
      have h_loc_1639 : D ⊆ f ⁻¹' C' := fun x hx => h_loc_2927 ⟨x, hx, rfl⟩
      have h1 : f ⁻¹' C' ⊆ D := h_loc_16272 _ h_irred_43 h_loc_1639
      have h2 : f '' (f ⁻¹' C') = C' := Set.image_preimage_eq_of_subset h_subset_37
      apply Set.Subset.antisymm
      · rw [← h2]
        exact Set.image_mono h1
      · exact h_loc_2927

theorem exists_component_of_ideal_product {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ exists_independent_linear_projections L J ↔
      ∃ D ∈ irreducibleComponents ↥(indexed_ideal_product L J).subscheme,
        ⇑(indexed_ideal_product L J).subschemeι '' D = C := by
  have h_loc_6245 : Topology.IsClosedEmbedding ⇑(indexed_ideal_product L J).subschemeι :=
    Scheme.Hom.isClosedEmbedding (indexed_ideal_product L J).subschemeι
  have hrange : Set.range ⇑(indexed_ideal_product L J).subschemeι
      = (↑(indexed_ideal_product L J).support : Set ↥Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  exact maximal_irreducible_iff_component h_loc_6245 hrange C

theorem indexed_component_closed {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) (hC : C ∈ exists_independent_linear_projections L J) : IsClosed C := by
  obtain ⟨D, hD, rfl⟩ := (exists_component_of_ideal_product L J C).mp hC
  exact (Scheme.Hom.isClosedEmbedding (indexed_ideal_product L J).subschemeι).isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ hD)

theorem finite_boundary_strata (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) : (exists_independent_linear_projections T.boundary J).Finite := by
  have := hT.is_noetherian_of_ideal_morphism
  have : TopologicalSpace.NoetherianSpace ↥(indexed_ideal_product T.boundary J).subscheme := inferInstance
  have h : exists_independent_linear_projections T.boundary J =
      (fun D => ⇑(indexed_ideal_product T.boundary J).subschemeι '' D) ''
        irreducibleComponents ↥(indexed_ideal_product T.boundary J).subscheme := by
    ext C
    rw [exists_component_of_ideal_product]
    exact Iff.rfl
  rw [h]
  exact Set.Finite.image _ (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ..)

private theorem boundary_components_disjoint (T : SchemeOverField.{u})
    (J : Finset (Fin T.boundary.length))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec)) :
    ∀ C₁ ∈ irreducibleComponents ↥(indexed_ideal_product T.boundary J).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(indexed_ideal_product T.boundary J).subscheme,
        (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
  have := eval2_smul_of_is_homogeneous
  rintro C₁ h₁ C₂ h₂ ⟨x, hx₁, hx₂⟩
  exact component_eq_of_common_point _
    (fun z => stalk_is_domain_of_smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec) z)
    h₁ h₂ hx₁ hx₂

theorem boundary_components_disjoint_1 (T : SchemeOverField.{u})
    (J : Finset (Fin T.boundary.length))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec))
    (C C' : Set ↥T.scheme) (hC : C ∈ exists_independent_linear_projections T.boundary J)
    (hC' : C' ∈ exists_independent_linear_projections T.boundary J) (eva_108 : C ≠ C') : Disjoint C C' := by
  obtain ⟨D, hD, rfl⟩ := (exists_component_of_ideal_product _ _ _).mp hC
  obtain ⟨D', hD', rfl⟩ := (exists_component_of_ideal_product _ _ _).mp hC'
  have hinj : Function.Injective ⇑(indexed_ideal_product T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (indexed_ideal_product T.boundary J).subschemeι).injective
  rw [Set.disjoint_left]
  rintro x ⟨d, hd, rfl⟩ ⟨d', hd', he⟩
  have h_diff_20 : d' = d := hinj he
  subst h_diff_20
  have h_loc_1639 : D = D' :=
    boundary_components_disjoint T J eval2_smul_of_is_homogeneous D hD D' hD' ⟨d', hd, hd'⟩
  exact eva_108 (by rw [h_loc_1639])

theorem boundary_component_union_open (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((indexed_ideal_product T.boundary J).subschemeι ≫ T.structure_morphism_to_spec))
    (𝒞 : Set (Set ↥T.scheme)) (h𝒞 : 𝒞 ⊆ exists_independent_linear_projections T.boundary J) :
    IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞) := by
  have := hT.is_noetherian_of_ideal_morphism
  have : TopologicalSpace.NoetherianSpace ↥(indexed_ideal_product T.boundary J).subscheme := inferInstance
  have hinj : Function.Injective ⇑(indexed_ideal_product T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (indexed_ideal_product T.boundary J).subschemeι).injective
  have key : ⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 =
      ⋃₀ {D : Set ↥(indexed_ideal_product T.boundary J).subscheme |
        D ∈ irreducibleComponents ↥(indexed_ideal_product T.boundary J).subscheme ∧
          ⇑(indexed_ideal_product T.boundary J).subschemeι '' D ∈ 𝒞} := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨C, h_arg_5814, hxC⟩ := hx
      obtain ⟨D, hD, rfl⟩ := (exists_component_of_ideal_product _ _ _).mp (h𝒞 h_arg_5814)
      obtain ⟨d, hd, hde⟩ := hxC
      have hdx : d = x := hinj hde
      subst hdx
      exact ⟨D, ⟨hD, h_arg_5814⟩, hd⟩
    · rintro x ⟨D, ⟨hD, h_arg_5079⟩, hxD⟩
      exact ⟨⇑(indexed_ideal_product T.boundary J).subschemeι '' D, h_arg_5079, ⟨x, hxD, rfl⟩⟩
  rw [key]
  exact union_disjoint_components
    (boundary_components_disjoint T J eval2_smul_of_is_homogeneous) (fun D hD => hD.1)

theorem boundary_open_support (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ exists_independent_linear_projections T.boundary J)
    (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (↑(boundary_open_ideal T.boundary J 𝒞 pri_108).support : Set ↥T.scheme) = ⋃₀ 𝒞 := by
  have := hT.is_noetherian_of_ideal_morphism
  have : TopologicalSpace.NoetherianSpace ↥(indexed_ideal_product T.boundary J).subscheme := inferInstance
  have hqc : QuasiCompact ((product_subscheme_open T.boundary J 𝒞 pri_108).ι ≫
      (indexed_ideal_product T.boundary J).subschemeι) := inferInstance
  have hsub : ⋃₀ 𝒞 ⊆ Set.range ⇑(indexed_ideal_product T.boundary J).subschemeι := by
    rintro x ⟨C, hC, hxC⟩
    obtain ⟨D, hD, rfl⟩ := (exists_component_of_ideal_product _ _ _).mp (h𝒞 hC)
    obtain ⟨d, hd, rfl⟩ := hxC
    exact ⟨d, rfl⟩
  have h0 : ⇑((product_subscheme_open T.boundary J 𝒞 pri_108).ι ≫ (indexed_ideal_product T.boundary J).subschemeι)
      = ⇑(indexed_ideal_product T.boundary J).subschemeι ∘ ⇑(product_subscheme_open T.boundary J 𝒞 pri_108).ι := rfl
  have rea_104 : Set.range ⇑(product_subscheme_open T.boundary J 𝒞 pri_108).ι
      = ⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 :=
    Scheme.Opens.range_ι _
  have hrange : Set.range ⇑((product_subscheme_open T.boundary J 𝒞 pri_108).ι ≫
      (indexed_ideal_product T.boundary J).subschemeι) = ⋃₀ 𝒞 := by
    rw [h0, Set.range_comp, rea_104]
    exact Set.image_preimage_eq_of_subset hsub
  have hfin : 𝒞.Finite := (finite_boundary_strata T hT J).subset h𝒞
  have hclosed : IsClosed (⋃₀ 𝒞) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion
      (fun C hC => indexed_component_closed T.boundary J C (h𝒞 hC))
  have h1 : (↑(boundary_open_ideal T.boundary J 𝒞 pri_108).support : Set ↥T.scheme)
      = closure (Set.range ⇑((product_subscheme_open T.boundary J 𝒞 pri_108).ι ≫
          (indexed_ideal_product T.boundary J).subschemeι)) :=
    Scheme.Hom.support_ker _
  rw [h1, hrange]
  exact hclosed.closure_eq

end SchemeGeometry_7

end
