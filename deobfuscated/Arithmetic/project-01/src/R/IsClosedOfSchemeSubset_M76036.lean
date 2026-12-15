import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.MemOrderAtLeastLocus_M29553
import R.MemComponentIffOfGeneralizing_M02424
import R.MarkedTransformPullback_M86067
import R.KernelFlatBaseChange_M04974
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StageStructureEq_M37177

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem comap_finset_sup {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem comap_finset_sup_1 {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem pullback_boundary_get (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.get (boundary_index_map T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary.get (boundary_index_map T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (SchemeOverField.length_pullback_boundary T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem pullback_boundary_indexed_product (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary (J.image (boundary_index_map T Y k' q g)) =
      (indexed_ideal_product T.boundary J).comap g := by
  rw [indexed_ideal_product_eq_sup, indexed_ideal_product_eq_sup, comap_finset_sup_1]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [pullback_boundary_get]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← pullback_boundary_get T Y k' q g j]
    exact le_iSup_of_le (boundary_index_map T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem boundary_image_index_map (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
          (J.image (boundary_index_map T Y k' q g))).support :
        Set ↥(T.pullback_scheme_with_ideal_over_field Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) := by
  have h : indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary (J.image (boundary_index_map T Y k' q g))
      = (indexed_ideal_product T.boundary J).comap g := pullback_boundary_indexed_product T Y k' q g J
  have h2 : (↑((indexed_ideal_product T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    support_comap_eq_preimage g (indexed_ideal_product T.boundary J)
  rw [h]
  exact h2

theorem pullback_boundary_projections (T : SchemeOverField.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary (J.image (boundary_index_map T Y k' q g)) ↔
      scheme_subset_condition C' (⇑g ⁻¹' (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := independent_projections_iff_support (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (J.image (boundary_index_map T Y k' q g)) C'
  rw [boundary_image_index_map T Y k' q g J] at h1
  exact h1

theorem scheme_subset_condition.is_closed_of_scheme_subset {Y : Scheme.{u}} {C S : Set ↥Y} (h : scheme_subset_condition C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have nonvanishing_on_closed_ball_of_frequently : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp nonvanishing_on_closed_ball_of_frequently

theorem scheme_subset_condition.integral_subset_monomial_estimate {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : scheme_subset_condition C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have nonvanishing_on_closed_ball_of_frequently : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have h_loc_16356 : IsClosed C := closure_eq_iff_isClosed.mp nonvanishing_on_closed_ball_of_frequently
  exact QuasiSober.sober hirr h_loc_16356

private theorem preirreducible_sunion {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu wed_100 h_loc_7303 h_loc_21860
  obtain ⟨x, hxU, hxu⟩ := h_loc_7303
  obtain ⟨y, hyU, hyv⟩ := h_loc_21860
  obtain ⟨t₁, h_arg_13077, h_arg_2575⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, h_loc_12750, h_arg_13315⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | eva_108
  · obtain ⟨z, hzt, h_arg_2793⟩ := hirr t₁ h_arg_13077 u v hu wed_100 ⟨x, h_arg_2575, hxu⟩ ⟨y, h_arg_13315, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_arg_13077, hzt⟩, h_arg_2793⟩
  · rcases hcc h_arg_13077 h_loc_12750 eva_108 with h | h
    · obtain ⟨z, hzt, h_arg_2793⟩ := hirr t₂ h_loc_12750 u v hu wed_100 ⟨x, h h_arg_2575, hxu⟩ ⟨y, h_arg_13315, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, h_loc_12750, hzt⟩, h_arg_2793⟩
    · obtain ⟨z, hzt, h_arg_2793⟩ := hirr t₁ h_arg_13077 u v hu wed_100 ⟨x, h_arg_2575, hxu⟩ ⟨y, h h_arg_13315, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_arg_13077, hzt⟩, h_arg_2793⟩

theorem exists_component_containing {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (h_le_13 : A ⊆ S) :
    ∃ C : Set ↥Y, scheme_subset_condition C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c h_mem_621 hcc uniform_point_valuation_bound
    obtain ⟨t, htc⟩ := uniform_point_valuation_bound
    have eva_108 : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (h_mem_621 htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨eva_108, preirreducible_sunion c hcc
        fun s hs => (h_mem_621 hs).1.2⟩, Set.sUnion_subset fun s hs => (h_mem_621 hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, h_le_13⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' h_le_3758 h_arg_6628
  exact subset_antisymm (hmax.2 ⟨hC', h_arg_6628⟩ h_le_3758) h_le_3758

theorem scheme_subset_condition.generic_point_closure_condition {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : scheme_subset_condition C' (⇑g ⁻¹' S)) {coordinate_values : ↥Y} (h_loc_11991 : IsGenericPoint coordinate_values C') :
    scheme_subset_condition (closure {g coordinate_values}) S ∧ Set.MapsTo (⇑g) C' (closure {g coordinate_values}) := by
  have h_subset_4 : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := h_subset_4
  have h_loc_11962 : closure ({coordinate_values} : Set ↥Y) = C' := h_loc_11991
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have h_loc_2541 : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have h_mem_1192 : coordinate_values ∈ C' := by
    rw [← h_loc_11962]
    exact subset_closure rfl
  have h_le_396 : g coordinate_values ∈ S := hsub h_mem_1192
  have h_subset_66 : closure ({g coordinate_values} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_le_396)
  have h_irred_1 : IsIrreducible (closure ({g coordinate_values} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g coordinate_values} : Set ↥X)) := by
    intro y hy
    refine h_loc_2541 y coordinate_values ?_
    rw [h_loc_11962]
    exact hy
  have h_le_4222 : IsIrreducible (closure ({g coordinate_values} : Set ↥X)) ∧
      closure ({g coordinate_values} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g coordinate_values} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g coordinate_values} : Set ↥X) := by
    refine ⟨h_irred_1, h_subset_66, ?_⟩
    intro E hE hDE h_mem_1776
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have h_loc_6097 : closure ({η} : Set ↥X) = closure E := hη
    have h_mem_918 : g coordinate_values ∈ E := hDE (subset_closure rfl)
    have h_loc_1807 : (η : ↥X) ⤳ g coordinate_values := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [h_loc_6097]
      exact subset_closure h_mem_918
    obtain ⟨h_loc_14354, hspec, h_mem_1242⟩ := hg h_loc_1807
    have h_loc_186 : g h_loc_14354 = η := h_mem_1242
    have h_loc_12067 : coordinate_values ∈ closure ({h_loc_14354} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have h_subset_59 : closure E ⊆ S := hS.closure_subset_iff.mpr h_mem_1776
    have h_loc_20309 : closure ({h_loc_14354} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g h_loc_14354} : Set ↥X) := h_loc_2541 z h_loc_14354 hz
      rw [h_loc_186, h_loc_6097] at h3
      exact h_subset_59 h3
    have h_subset_88 : C' ⊆ closure ({h_loc_14354} : Set ↥Y) := by
      rw [← h_loc_11962]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_loc_12067) isClosed_closure
    have heq : closure ({h_loc_14354} : Set ↥Y) = C' :=
      hmax (closure ({h_loc_14354} : Set ↥Y)) isIrreducible_singleton.closure h_subset_88 h_loc_20309
    have h_mem_175 : h_loc_14354 ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have h_mem_1686 : η ∈ closure ({g coordinate_values} : Set ↥X) := by
      have h4 := hmaps h_mem_175
      rwa [h_loc_186] at h4
    have h_subset_17 : closure E ⊆ closure ({g coordinate_values} : Set ↥X) := by
      rw [← h_loc_6097]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_1686) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure h_subset_17) hDE
  exact ⟨h_le_4222, hmaps⟩

theorem exists_component_preimage {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : scheme_subset_condition C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, scheme_subset_condition C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (coordinate_values : ↥Y) (ξ : ↥X), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have h_loc_6240 : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := scheme_subset_condition.integral_subset_monomial_estimate hC hS
  have h_loc_10689 : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, h_le_3171⟩ := hC
  have h_loc_10218 : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [h_loc_10689]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr h_loc_10218
  obtain ⟨y₀, h_arg_14075, h_arg_26⟩ := hg hspec
  have h_loc_5501 : g y₀ = ξ := h_arg_26
  have h_mem_1144 : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp h_arg_14075
  have h_mem_934 : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [h_loc_10689] at h1
  have h_mem_89 : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [h_loc_5501]; exact hCS h_mem_934
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_89) h_loc_6240
  obtain ⟨C', hC', h_loc_1535⟩ :=
    exists_component_containing (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have h_mem_1237 : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact h_loc_1535 (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := scheme_subset_condition.generic_point_closure_condition g hg hS hC' hζ
    obtain ⟨h_irred_29, h_loc_20309, -⟩ := hcomp
    have h_loc_2327 : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [h_loc_2327]; exact h_mem_1237
    have abv_100 := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at abv_100
    rw [h_loc_5501] at abv_100
    have h_subset_78 : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← h_loc_10689]
      exact closure_minimal (Set.singleton_subset_iff.mpr abv_100) isClosed_closure
    exact h_le_3171 (closure ({g ζ} : Set ↥X)) h_irred_29 h_subset_78 h_loc_20309
  obtain ⟨h_loc_4676, h_loc_21639⟩ := scheme_subset_condition.integral_subset_monomial_estimate hC' h_loc_6240
  have h_loc_5556 : Set.MapsTo (⇑g) C' C := by
    have h7 := (scheme_subset_condition.generic_point_closure_condition g hg hS hC' h_loc_21639).2
    rwa [key h_loc_4676 h_loc_21639] at h7
  refine ⟨C', hC', h_loc_1535 h_mem_1144, h_loc_5556, ?_⟩
  intro ζ ξ₂ h_loc_2328 h_loc_6534
  have h_loc_9582 : closure ({g ζ} : Set ↥X) = C := key ζ h_loc_2328
  have h_loc_102 : closure ({ξ₂} : Set ↥X) = C := h_loc_6534
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [h_loc_102, ← h_loc_9582]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have par_101 : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [h_loc_9582, ← h_loc_102]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr par_101).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem exists_subscheme_comap_pullback {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def comap_subscheme_morphism_1 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (exists_subscheme_comap_pullback W g).choose

theorem subscheme_comap_pullback {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (comap_subscheme_morphism_1 W g) (W.comap g).subschemeι W.subschemeι g :=
  (exists_subscheme_comap_pullback W g).choose_spec

theorem subscheme_comap_square {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    comap_subscheme_morphism_1 W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (subscheme_comap_pullback W g).w

theorem flat_pullback_gap_basis_relation (T : SchemeOverField.{u}) (_hT : T.theta_value_entry_nonvanishing)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_arg_2124 : (T.pullback_scheme_with_ideal_over_field Y k' q g).theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
      (J.image (boundary_index_map T Y k' q g))) :
    ∃ C ∈ exists_independent_linear_projections T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    (indexed_ideal_product T.boundary J).support.2
  have hcomp : scheme_subset_condition C'
      (⇑g ⁻¹' (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme)) :=
    (pullback_boundary_projections T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨h_loc_13854, h_loc_7967⟩ := scheme_subset_condition.integral_subset_monomial_estimate hcomp hS'
  obtain ⟨h_mem_1238, hmaps⟩ := scheme_subset_condition.generic_point_closure_condition g hg hS hcomp h_loc_7967
  refine ⟨closure ({g h_loc_13854} : Set ↥T.scheme),
    (independent_projections_iff_support T.boundary J (closure ({g h_loc_13854} : Set ↥T.scheme))).mpr h_mem_1238, hmaps, ?_⟩
  intro coordinate_values ξ h_loc_11991 hξ
  have h1 : coordinate_values = h_loc_13854 := h_loc_11991.eq h_loc_7967
  have h2 : IsGenericPoint (g h_loc_13854) (closure ({g h_loc_13854} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem flat_pullback_gap_basis_comparison (T : SchemeOverField.{u}) (_hT : T.theta_value_entry_nonvanishing)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_arg_2124 : (T.pullback_scheme_with_ideal_over_field Y k' q g).theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ exists_independent_linear_projections T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
        (J.image (boundary_index_map T Y k' q g)),
      y ∈ C' ∧
        ∀ (coordinate_values : ↥Y) (ξ : ↥T.scheme), IsGenericPoint coordinate_values C' → IsGenericPoint ξ C → g coordinate_values = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    (indexed_ideal_product T.boundary J).support.2
  have analytic_geometry : scheme_subset_condition C (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    (independent_projections_iff_support T.boundary J C).mp hC
  obtain ⟨C', h_mem_2525, h_arg_13353, hmaps, hgen⟩ :=
    exists_component_preimage g hg hS analytic_geometry y hy
  exact ⟨C', (pullback_boundary_projections T Y k' q g J C').mpr h_mem_2525, h_arg_13353, hgen⟩

private def subscheme_open_of_preimage {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem quasi_compact_comp_of_noetherian {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem open_subscheme_preimage {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((subscheme_open_of_preimage W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((subscheme_open_of_preimage W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((subscheme_open_of_preimage W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (comap_subscheme_morphism_1 W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (subscheme_comap_square W g)
  have h_loc_4613 : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(comap_subscheme_morphism_1 W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [h_loc_4613]
    exact hA.preimage (comap_subscheme_morphism_1 W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : subscheme_open_of_preimage (W.comap g) (⇑g ⁻¹' A) hopen
      = comap_subscheme_morphism_1 W g ⁻¹ᵁ subscheme_open_of_preimage W A hA := by
    apply TopologicalSpace.Opens.ext
    exact h_loc_4613
  rw [hV]
  have h_le_7863 := (AlgebraicGeometry.isPullback_morphismRestrict (comap_subscheme_morphism_1 W g)
    (subscheme_open_of_preimage W A hA)).paste_vert (subscheme_comap_pullback W g)
  have := quasi_compact_of_pullback h_le_7863
  exact (kernel_flat_base_change h_le_7863).symm

theorem is_open_component_union_pullback (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullback_scheme_with_ideal_over_field Y k' q g).theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ exists_independent_linear_projections T.boundary J)
    (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ h_loc_17811 : IsOpen (⇑(indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
            (J.image (boundary_index_map T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
              (J.image (boundary_index_map T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (boundary_open_ideal T.boundary J 𝒞 pri_108).comap g =
        boundary_open_ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
          (J.image (boundary_index_map T Y k' q g))
          {C' : Set ↥Y | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
              (J.image (boundary_index_map T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_loc_17811 := by
  classical
  have := hT.is_noetherian_of_ideal_morphism
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have h_loc_2178 : IsClosed (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    (indexed_ideal_product T.boundary J).support.2
  have h_loc_2099 : IsClosed (⇑g ⁻¹' (↑(indexed_ideal_product T.boundary J).support : Set ↥T.scheme)) :=
    h_loc_2178.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
        (J.image (boundary_index_map T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, h_arg_5814, hmaps⟩, h_arg_13353⟩
      exact ⟨C, h_arg_5814, hmaps h_arg_13353⟩
    · rintro ⟨C, h_arg_5814, h_loc_14410⟩
      obtain ⟨C', h_arg_2470, h_arg_13353, hgen⟩ :=
        flat_pullback_gap_basis_comparison T hT Y k' q g hT' J C (h𝒞 h_arg_5814) y h_loc_14410
      obtain ⟨C₀, h_arg_4090, h_arg_12901, h_loc_12276⟩ :=
        flat_pullback_gap_basis_relation T hT Y k' q g hT' J C' h_arg_2470
      obtain ⟨coordinate_values, h_loc_11991⟩ := scheme_subset_condition.integral_subset_monomial_estimate
        ((pullback_boundary_projections T Y k' q g J C').mp h_arg_2470) h_loc_2099
      obtain ⟨ξ, hξ⟩ := scheme_subset_condition.integral_subset_monomial_estimate
        ((independent_projections_iff_support T.boundary J C).mp (h𝒞 h_arg_5814)) h_loc_2178
      obtain ⟨h_loc_13854, h_loc_7967⟩ := scheme_subset_condition.integral_subset_monomial_estimate
        ((independent_projections_iff_support T.boundary J C₀).mp h_arg_4090) h_loc_2178
      have h1 : g coordinate_values = ξ := hgen coordinate_values ξ h_loc_11991 hξ
      have h2 : g coordinate_values = h_loc_13854 := h_loc_12276 coordinate_values h_loc_13854 h_loc_11991 h_loc_7967
      have h_loc_22751 : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have h_loc_3517 : closure ({h_loc_13854} : Set ↥T.scheme) = C₀ := h_loc_7967
      have h3 : C₀ = C := by rw [← h_loc_3517, ← h_loc_22751, ← h1, ← h2]
      refine ⟨C', ⟨h_arg_2470, C, h_arg_5814, ?_⟩, h_arg_13353⟩
      rw [← h3]
      exact h_arg_12901
  have hqc := quasi_compact_comp_of_noetherian
    (subscheme_open_of_preimage (indexed_ideal_product T.boundary J) (⋃₀ 𝒞) pri_108).ι
    (indexed_ideal_product T.boundary J).subschemeι hns
  obtain ⟨h', exists_det_difference_representation⟩ := open_subscheme_preimage g (indexed_ideal_product T.boundary J)
    (indexed_ideal_product (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary (J.image (boundary_index_map T Y k' q g)))
    (pullback_boundary_indexed_product T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ exists_independent_linear_projections (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary
        (J.image (boundary_index_map T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU pri_108 hqc
  exact ⟨h', exists_det_difference_representation⟩

def marked_ideal_condition_1 (T : SchemeOverField.{u}) : Prop :=
  ∀ x ∈ order_at_least_locus T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem exists_local_boundary_monomial (T : SchemeOverField.{u}) :
    marked_ideal_condition_1 T ↔
      ∀ x ∈ order_at_least_locus T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end SchemeGeometry_7

end
