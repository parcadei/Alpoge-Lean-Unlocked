import Mathlib
import R.CompBaseApply_M09175
import R.ExistsCommonNumberField_M94334
import R.TransformEqComapConstruction_M47406
import R.IdealSheafImageEqKernel_M61719
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.CompAppTopApply_M28711
import R.NotMemSupportOfRestrictEqTop_M78761
import R.EtaleCoordinateChart_M97060
import R.ClosedImmersionOfClopen_M06676
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IdealSheafImageEqKer_M03029

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem map_inf_of_flat {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) (I J : Ideal R) :
    Ideal.map φ (I ⊓ J) = Ideal.map φ I ⊓ Ideal.map φ J := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).1
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).2
  · intro y hy
    obtain ⟨x, rfl⟩ := hφ.2 y
    obtain ⟨a, ha, hax⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).1
    obtain ⟨b, hb, hbx⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).2
    have h_loc_2160 : a = x := hφ.1 hax
    have h_loc_9997 : b = x := hφ.1 hbx
    refine Ideal.mem_map_of_mem φ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
    · rwa [h_loc_2160] at ha
    · rwa [h_loc_9997] at hb

private theorem bijective_app_le_image_1 {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (S : A.Opens) (e : S ≤ f ⁻¹ᵁ (f ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE f (f ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE f (f ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' f S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem restrict_ideal_inf {Y : Scheme.{u}} (A B : Y.IdealSheafData) (U : Y.Opens) :
    restrict_ideal_sheaf (A ⊓ B) U = restrict_ideal_sheaf A U ⊓ restrict_ideal_sheaf B U := by
  simp only [restrict_ideal_sheaf_eq_comap_1]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have h_loc_14748 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
  have hpre : U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) = V.1 := U.ι.preimage_image_eq V.1
  have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := hpre.ge
  have hbij := bijective_app_le_image_1 U.ι V.1 e
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  rw [Scheme.IdealSheafData.comap_ideal_affine (A ⊓ B) U.ι ⟨_, h_loc_14748⟩ V e,
    Scheme.IdealSheafData.comap_ideal_affine A U.ι ⟨_, h_loc_14748⟩ V e,
    Scheme.IdealSheafData.comap_ideal_affine B U.ι ⟨_, h_loc_14748⟩ V e]
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  exact map_inf_of_flat _ hbij _ _

theorem ideal_image_comap_of_support_subset {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (U : Y.Opens) (h_arg_882 : IsClosed (U : Set Y))
    (int_109 : (Z.support : Set Y) ⊆ (U : Set Y)) :
    ideal_sheaf_image_1 U.ι (Z.comap U.ι) = Z := by
  have hmem : ∀ x : ↥Z.subscheme, x ∈ (Z.subschemeι ⁻¹ᵁ U) := by
    intro x
    have hx : Z.subschemeι.base x ∈ (Z.support : Set Y) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self x
    exact int_109 hx
  have key : ∀ y : ↥Z.subscheme,
      y ∈ Set.range ⇑(Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)).base := by
    intro y
    rw [Scheme.Opens.range_ι]
    exact hmem y
  obtain ⟨e, he⟩ : ∃ e : Z.subscheme ⟶ (Z.subschemeι ⁻¹ᵁ U).toScheme,
      e ≫ Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) = 𝟙 Z.subscheme := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) (𝟙 Z.subscheme)
      (fun y _ => key y), ?_⟩
    exact IsOpenImmersion.lift_fac ..
  have h2 : Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ e = 𝟙 (Z.subschemeι ⁻¹ᵁ U).toScheme := by
    rw [← cancel_mono (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)), Category.assoc, he,
      Category.comp_id, Category.id_comp]
  have : IsIso (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) := ⟨⟨e, h2, he⟩⟩
  rw [ideal_sheaf_image_eq_ker, ← ker_restrict_subscheme Z U,
    kernel_eq_of_iso (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ Z.subschemeι) Z.subschemeι
      (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) rfl,
    Scheme.IdealSheafData.ker_subschemeι]

private theorem comp_base_apply_2 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    ⇑(a ≫ b).base = ⇑b.base ∘ ⇑a.base := by
  funext x
  simp

private theorem closed_embedding_open_comp {S Y : Scheme.{u}} (f : S ⟶ Y)
    [IsClosedImmersion f] (U : S.Opens) (hU : IsClosed (U : Set S)) :
    Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base := by
  have h_loc_23873 : Topology.IsClosedEmbedding ⇑U.ι.base := by
    refine ⟨U.ι.isOpenEmbedding.toIsEmbedding, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hU
  rw [comp_base_apply_2]
  exact (Scheme.Hom.isClosedEmbedding f).comp h_loc_23873

theorem support_ker_restrict_eq_image {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) :
    ((Scheme.Hom.ker (U.ι ≫ f)).support : Set Y) = ⇑f.base '' (U : Set S) := by
  have hce : Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base :=
    closed_embedding_open_comp f U hU
  have : QuasiCompact (U.ι ≫ f) := by
    constructor
    intro V _ hV
    exact hce.isCompact_preimage hV
  have hrange : Set.range ⇑(U.ι ≫ f).base = ⇑f.base '' (U : Set S) := by
    rw [comp_base_apply_2, Set.range_comp, Scheme.Opens.range_ι]
  have hclosed : IsClosed (⇑f.base '' (U : Set S)) := by
    rw [← hrange]
    exact hce.isClosed_range
  have nonvanishing_on_closed_ball_of_frequently : closure (Set.range ⇑(U.ι ≫ f).base) = ⇑f.base '' (U : Set S) := by
    rw [hrange]
    exact hclosed.closure_eq
  rw [Scheme.Hom.support_ker]
  exact nonvanishing_on_closed_ball_of_frequently

private theorem range_comp_base {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    Set.range ⇑(a ≫ b).base = ⇑b.base '' Set.range ⇑a.base := by
  rw [comp_base_apply_2, Set.range_comp]

private theorem quasi_compact_of_closed_embedding {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : Topology.IsClosedEmbedding ⇑g.base) : QuasiCompact g := by
  constructor
  intro V _ hV
  exact hg.isCompact_preimage hV

private theorem range_restricted_inclusion {S Y : Scheme.{u}} (f : S ⟶ Y) (U : S.Opens)
    (W : Y.Opens) (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base
      = Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base := by
  have h2 : (((U.ι ≫ f) ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme)
      = ⇑U.ι.base ⁻¹' ((f ⁻¹ᵁ W : S.Opens) : Set S) := rfl
  rw [range_comp_base, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h2,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  refine Set.inter_eq_left.mpr ?_
  intro x hx
  exact hW hx

theorem restrict_ker_open_comp {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) (W : Y.Opens)
    (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    restrict_ideal_sheaf (Scheme.Hom.ker (U.ι ≫ f)) W = restrict_ideal_sheaf (Scheme.Hom.ker f) W := by
  have h_loc_13411 : Topology.IsClosedEmbedding ⇑f.base := Scheme.Hom.isClosedEmbedding f
  have h_loc_22790 : IsClosedImmersion U.ι :=
    AlgebraicGeometry.Scheme.Opens.closed_immersion_of_clopen U hU
  have h_loc_10369 : QuasiCompact f := quasi_compact_of_closed_embedding f h_loc_13411
  have h_loc_13921 : QuasiCompact (U.ι ≫ f) := by
    refine quasi_compact_of_closed_embedding _ ?_
    rw [comp_base_apply_2]
    exact h_loc_13411.comp (Scheme.Hom.isClosedEmbedding U.ι)
  have hrange : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base
      = Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base :=
    (range_restricted_inclusion f U W hW).symm
  have hfac : ∀ e : (f ⁻¹ᵁ W).toScheme ⟶ ((U.ι ≫ f) ⁻¹ᵁ W).toScheme,
      e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) →
      e ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W := by
    intro e he
    have lie_bracket_eq_zero_of_ne : (e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W)) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) := by
      rw [Category.assoc]
      exact he
    rw [← cancel_mono (Scheme.Opens.ι W), Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc, lie_bracket_eq_zero_of_ne]
  have key : (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W :=
    hfac _ (IsOpenImmersion.isoOfRangeEq_hom_fac ..)
  rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, kernel_comap_open_immersion (U.ι ≫ f) W,
    kernel_comap_open_immersion f W]
  exact (kernel_eq_of_iso (f ∣_ W) ((U.ι ≫ f) ∣_ W)
    (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom key).symm

theorem restrict_transform_congr {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z : Y.IdealSheafData) (W : Y.Opens) (A B : Y.IdealSheafData)
    (h : restrict_ideal_sheaf A W = restrict_ideal_sheaf B W) :
    restrict_ideal_sheaf (transform_ideal_sheaf f Z A) (f ⁻¹ᵁ W)
      = restrict_ideal_sheaf (transform_ideal_sheaf f Z B) (f ⁻¹ᵁ W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  have hA : restrict_ideal_sheaf (transform_ideal_sheaf f Z A) (f ⁻¹ᵁ W)
      = transform_ideal_sheaf (f ∣_ W) (restrict_ideal_sheaf Z W) (restrict_ideal_sheaf A W) := by
    rw [restrict_transform_ideal_sheaf f Z A (f ⁻¹ᵁ W), hcomp,
      transform_comp_open W (f ∣_ W) Z A]
  have hB : restrict_ideal_sheaf (transform_ideal_sheaf f Z B) (f ⁻¹ᵁ W)
      = transform_ideal_sheaf (f ∣_ W) (restrict_ideal_sheaf Z W) (restrict_ideal_sheaf B W) := by
    rw [restrict_transform_ideal_sheaf f Z B (f ⁻¹ᵁ W), hcomp,
      transform_comp_open W (f ∣_ W) Z B]
  rw [hA, hB, h]

private theorem closed_square_ideal_restriction {S Y S₁ Y₁ : Scheme.{u}}
    [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁))
    (exists_det_difference_representation : Scheme.Hom.ker ι₁ = transform_ideal_sheaf f Z (Scheme.Hom.ker ι))
    (W₁ W₂ : Y.Opens) (hcov : ∀ y : Y, y ∈ W₁ ∨ y ∈ W₂)
    (h₁ : (ι ⁻¹ᵁ W₁ : S.Opens) ≤ U)
    (h₂ : ∀ x : S, x ∈ U → ι.base x ∉ W₂) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = transform_ideal_sheaf f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have hbase : ∀ x : S₁, f.base (ι₁.base x) = ι.base (g.base x) := by
    intro x
    have h_le_3732 : (ι₁ ≫ f).base x = f.base (ι₁.base x) := by simp
    have h_loc_110 : (g ≫ ι).base x = ι.base (g.base x) := by simp
    rw [← h_le_3732, ← h_loc_110, hsq]
  have h_loc_19310 : (ι₁ ⁻¹ᵁ (f ⁻¹ᵁ W₁) : S₁.Opens) ≤ (g ⁻¹ᵁ U : S₁.Opens) := by
    intro x hx
    have hx' : f.base (ι₁.base x) ∈ W₁ := hx
    rw [hbase x] at hx'
    have hmem : g.base x ∈ (ι ⁻¹ᵁ W₁ : S.Opens) := hx'
    exact h₁ hmem
  refine ideal_sheaf_ext_of_cover _ _
    (fun b : Bool => cond b (f ⁻¹ᵁ W₁) (f ⁻¹ᵁ W₂)) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    refine TopologicalSpace.Opens.mem_iSup.mpr ?_
    rcases hcov (f.base y) with hy | hy
    · exact ⟨true, hy⟩
    · exact ⟨false, hy⟩
  · intro b
    cases b with
    | false =>
      show restrict_ideal_sheaf (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂)
        = restrict_ideal_sheaf (transform_ideal_sheaf f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₂)
      have t1 : restrict_ideal_sheaf (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂) = ⊤ := by
        refine (restrict_eq_top_iff_disjoint_support _ _).mpr ?_
        intro y hy hmem
        have h_loc_11548 : y ∈ ((Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)).support : Set ↥Y₁) := hmem
        rw [support_ker_restrict_eq_image ι₁ (g ⁻¹ᵁ U) hU₁] at h_loc_11548
        obtain ⟨x, hxU, rfl⟩ := h_loc_11548
        have h_loc_4638 : g.base x ∈ U := hxU
        have hfy : f.base (ι₁.base x) ∈ W₂ := hy
        rw [hbase x] at hfy
        exact h₂ (g.base x) h_loc_4638 hfy
      have t2 : restrict_ideal_sheaf (Scheme.Hom.ker (U.ι ≫ ι)) W₂ = ⊤ := by
        refine (restrict_eq_top_iff_disjoint_support _ _).mpr ?_
        intro y hy hmem
        have h_loc_11548 : y ∈ ((Scheme.Hom.ker (U.ι ≫ ι)).support : Set ↥Y) := hmem
        rw [support_ker_restrict_eq_image ι U hU] at h_loc_11548
        obtain ⟨x, hxU, rfl⟩ := h_loc_11548
        have h_loc_4638 : x ∈ U := hxU
        exact h₂ x h_loc_4638 hy
      have matrix_submodule_bound_combined : restrict_ideal_sheaf (Scheme.Hom.ker (U.ι ≫ ι)) W₂
          = restrict_ideal_sheaf (⊤ : Y.IdealSheafData) W₂ := by
        rw [t2]
        exact (Scheme.IdealSheafData.comap_top ..).symm
      have htop : transform_ideal_sheaf f Z (⊤ : Y.IdealSheafData) = (⊤ : Y₁.IdealSheafData) := by
        refine le_antisymm le_top ?_
        have hle := comap_le_transform f Z (⊤ : Y.IdealSheafData)
        rwa [Scheme.IdealSheafData.comap_top] at hle
      rw [t1, restrict_transform_congr f Z W₂ _ _ matrix_submodule_bound_combined, htop]
      exact (Scheme.IdealSheafData.comap_top ..).symm
    | true =>
      show restrict_ideal_sheaf (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₁)
        = restrict_ideal_sheaf (transform_ideal_sheaf f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₁)
      have e1 := restrict_ker_open_comp ι₁ (g ⁻¹ᵁ U) hU₁ (f ⁻¹ᵁ W₁) h_loc_19310
      have e2 := restrict_ker_open_comp ι U hU W₁ h₁
      rw [e1, exists_det_difference_representation, restrict_transform_congr f Z W₁ _ _ e2]

theorem closed_square_ideal_image {S Y S₁ Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (exists_det_difference_representation : Scheme.Hom.ker ι₁ = transform_ideal_sheaf f Z (Scheme.Hom.ker ι)) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = transform_ideal_sheaf f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have h_loc_7554 : Topology.IsClosedEmbedding ⇑ι.base := Scheme.Hom.isClosedEmbedding ι
  have hinj : Function.Injective ⇑ι.base := h_loc_7554.toIsEmbedding.injective
  have h_loc_17926 : IsClosed ((U : Set S)ᶜ) := isClosed_compl_iff.mpr U.isOpen
  have h_loc_17194 : IsClosed (⇑ι.base '' (U : Set S)) := h_loc_7554.isClosedMap _ hU
  have h_loc_21320 : IsClosed (⇑ι.base '' ((U : Set S)ᶜ)) := h_loc_7554.isClosedMap _ h_loc_17926
  have hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁) :=
    isOpen_compl_iff.mp (g ⁻¹ᵁ (⟨(U : Set S)ᶜ, hU.isOpen_compl⟩ : S.Opens)).isOpen
  refine closed_square_ideal_restriction ι ι₁ g f hsq Z U hU hU₁ exists_det_difference_representation
    ⟨(⇑ι.base '' ((U : Set S)ᶜ))ᶜ, h_loc_21320.isOpen_compl⟩
    ⟨(⇑ι.base '' (U : Set S))ᶜ, h_loc_17194.isOpen_compl⟩ ?_ ?_ ?_
  · intro y
    by_cases hy : y ∈ ⇑ι.base '' (U : Set S)
    · left
      obtain ⟨x, hxU, rfl⟩ := hy
      show ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ
      rintro ⟨x', h_arg_1132, hx'⟩
      have hx'U : x' ∈ (U : Set S) := by
        rw [hinj hx']
        exact hxU
      exact absurd hx'U h_arg_1132
    · right
      show y ∈ (⇑ι.base '' (U : Set S))ᶜ
      exact hy
  · intro x hx
    have hx' : ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ := hx
    by_contra hxU
    exact absurd (show ι.base x ∈ ⇑ι.base '' ((U : Set S)ᶜ) from ⟨x, hxU, rfl⟩) hx'
  · intro x hxU hmem
    have h_loc_11548 : ι.base x ∈ (⇑ι.base '' (U : Set S))ᶜ := hmem
    exact absurd (show ι.base x ∈ ⇑ι.base '' (U : Set S) from ⟨x, hxU, rfl⟩) h_loc_11548

theorem restrict_pullback_eq_stratum_ideal {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (Z : Y.IdealSheafData) (W : Y.Opens) :
    restrict_ideal_sheaf (pullback_ideal_sheaf f Z) (f ⁻¹ᵁ W)
      = pullback_ideal_sheaf (f ∣_ W) (restrict_ideal_sheaf Z W) := by
  show (Z.comap f).comap (Scheme.Opens.ι (f ⁻¹ᵁ W))
      = (Z.comap (Scheme.Opens.ι W)).comap (f ∣_ W)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    morphismRestrict_ι]

theorem transform_restrict {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z D : Y.IdealSheafData) (W : Y.Opens) :
    restrict_ideal_sheaf (transform_ideal_sheaf f Z D) (f ⁻¹ᵁ W)
      = transform_ideal_sheaf (f ∣_ W) (restrict_ideal_sheaf Z W) (restrict_ideal_sheaf D W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  rw [restrict_transform_ideal_sheaf f Z D (f ⁻¹ᵁ W), hcomp,
    transform_comp_open W (f ∣_ W) Z D]

end SchemeGeometry_7
