import Mathlib
import R.EtaleCoordinateChart_M97060
import R.IsNoetherianOfAffineSections_M62918
import R.ClosedImmersionOfClopen_M06676
import R.SectionsMapBijectiveOfImageEq_M08805
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def ideal_sheaf_of_subscheme_open {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    X.IdealSheafData :=
  (Scheme.Opens.ι W ≫ Z.subschemeι).ker

theorem subscheme_open_ideal_eq_ker {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    ideal_sheaf_of_subscheme_open Z W = (Scheme.Opens.ι W ≫ Z.subschemeι).ker := rfl

theorem support_subscheme_open_ideal {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (hW : IsClosed (W : Set Z.subscheme)) :
    ((ideal_sheaf_of_subscheme_open Z W).support : Set X) = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
  have h_loc_23402 : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_loc_8914 : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_loc_21162 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine h_loc_23402.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_loc_8914]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  have hcomp : ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base ∘ ⇑(Scheme.Opens.ι W).base := rfl
  have hrange : Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
    rw [hcomp, Set.range_comp, h_loc_8914]
  rw [subscheme_open_ideal_eq_ker, Scheme.Hom.support_ker]
  show closure (Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base)
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  rw [hrange]
  exact hclosed.closure_eq

private theorem subscheme_open_iso_comp {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    ∃ e : W.toScheme ⟶ (ideal_sheaf_of_subscheme_open Z W).subscheme, IsIso e ∧
      e ≫ (ideal_sheaf_of_subscheme_open Z W).subschemeι = Scheme.Opens.ι W ≫ Z.subschemeι := by
  have : IsClosedImmersion (Scheme.Opens.ι W) := W.closed_immersion_of_clopen hW
  have : IsClosedImmersion (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have exists_det_difference_representation : (Scheme.Opens.ι W ≫ Z.subschemeι).ker = (ideal_sheaf_of_subscheme_open Z W).subschemeι.ker :=
    (Scheme.IdealSheafData.ker_subschemeι (ideal_sheaf_of_subscheme_open Z W)).symm
  refine ⟨IsClosedImmersion.lift (ideal_sheaf_of_subscheme_open Z W).subschemeι
      (Scheme.Opens.ι W ≫ Z.subschemeι) (le_of_eq exists_det_difference_representation.symm), ?_,
    IsClosedImmersion.lift_fac _ _ _⟩
  exact IsClosedImmersion.isIso_of_ker_eq (Scheme.Opens.ι W ≫ Z.subschemeι)
    (ideal_sheaf_of_subscheme_open Z W).subschemeι _ (IsClosedImmersion.lift_fac _ _ _) exists_det_difference_representation

theorem smooth_open_subscheme {X S : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (g : X ⟶ S)
    [Smooth (Z.subschemeι ≫ g)] :
    Smooth ((ideal_sheaf_of_subscheme_open Z W).subschemeι ≫ g) := by
  obtain ⟨e, he, hfac⟩ := subscheme_open_iso_comp Z W hW
  have := he
  have eval2_smul_of_is_homogeneous : Smooth (Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  have h_mem_526 : inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g
      = (ideal_sheaf_of_subscheme_open Z W).subschemeι ≫ g := by
    rw [← Category.assoc (Scheme.Opens.ι W) Z.subschemeι g, ← hfac, Category.assoc,
      IsIso.inv_hom_id_assoc]
  have key : Smooth (inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  rwa [h_mem_526] at key

private theorem comap_eq_pullback_ker {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    I.comap f = (Limits.pullback.fst f I.subschemeι).ker := rfl

private theorem comap_open_eq_restrict_ker {T : Scheme.{u}} (K : T.IdealSheafData)
    (V : T.Opens) : K.comap (Scheme.Opens.ι V) = (K.subschemeι ∣_ V).ker := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  rw [comap_eq_pullback_ker, ← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem open_image_preimage_eq_1 {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ O) = O := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine inf_eq_right.mpr ?_
  intro x hx
  show x ∈ Set.range ⇑(Scheme.Opens.ι V).base
  rw [Scheme.Opens.range_ι]
  exact h hx

private theorem injective_open_inclusion_app {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Function.Injective (CommRingCat.Hom.hom ((Scheme.Opens.ι V).app O)) := by
  have hb := AlgebraicGeometry.IsOpenImmersion.sections_map_bijective_of_image_eq (Scheme.Opens.ι V) O
    (Scheme.Opens.ι V ⁻¹ᵁ O) le_rfl (open_image_preimage_eq_1 V O h)
  rw [Scheme.Hom.app_eq_appLE]
  exact hb.1

private theorem restricted_app_ideal_map {Y T : Scheme.{u}} (m : Y ⟶ T) (V : T.Opens)
    (P : V.toScheme.affineOpens)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) :
    RingHom.ker (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
      = Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V)
            (Scheme.Opens.ι V ''ᵁ P.1) P.1 e))
          (RingHom.ker (CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1)))) := by
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have h_loc_18333 : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have h_le_5864 : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le ..
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => h_le_5864 hx
  have h_loc_2541 : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [h_loc_18333]
    exact open_image_preimage_eq_1 (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := AlgebraicGeometry.IsOpenImmersion.sections_map_bijective_of_image_eq (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (AlgebraicGeometry.IsOpenImmersion.sections_map_bijective_of_image_eq
    (Scheme.Opens.ι (m ⁻¹ᵁ V)) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1))
    ((m ∣_ V) ⁻¹ᵁ P.1) h_loc_18333.le h_loc_2541).1
  have hsq : Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e ≫
        (m ∣_ V).app P.1
      = m.app (Scheme.Opens.ι V ''ᵁ P.1) ≫
        Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_loc_18333.le := by
    rw [Scheme.Hom.app_eq_appLE (m ∣_ V), Scheme.Hom.app_eq_appLE m,
      Scheme.Hom.appLE_comp_appLE (m ∣_ V) (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1
        ((m ∣_ V) ⁻¹ᵁ P.1) e le_rfl,
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι (m ⁻¹ᵁ V)) m (Scheme.Opens.ι V ''ᵁ P.1)
        (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) le_rfl h_loc_18333.le]
    exact AlgebraicGeometry.Scheme.Hom.app_le_congr_1 (morphismRestrict_ι m V) _ _ _ _
  have h_loc_7192 : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_loc_18333.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← h_loc_7192 x, hy, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, h_loc_7192 x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]

theorem restrict_subscheme_open_eq {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : (Z.subschemeι ⁻¹ᵁ U) ≤ W) :
    restrict_ideal_sheaf (ideal_sheaf_of_subscheme_open Z W) U = restrict_ideal_sheaf Z U := by
  have h_loc_23402 : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_loc_8914 : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_loc_21162 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun V _ hVc => ?_⟩
    refine h_loc_23402.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_loc_8914]
    exact hVc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have h_loc_4885 : QuasiCompact ((ideal_sheaf_of_subscheme_open Z W).subschemeι ∣_ U) := inferInstance
  have h_loc_23081 : QuasiCompact (Z.subschemeι ∣_ U) := inferInstance
  rw [restrict_ideal_sheaf_eq_comap_1 (ideal_sheaf_of_subscheme_open Z W) U, restrict_ideal_sheaf_eq_comap_1 Z U,
    comap_open_eq_restrict_ker (ideal_sheaf_of_subscheme_open Z W) U,
    comap_open_eq_restrict_ker Z U]
  refine Scheme.IdealSheafData.ext ?_
  funext P
  have h_loc_16706 : IsAffineOpen (Scheme.Opens.ι U ''ᵁ P.1) :=
    P.2.image_of_isOpenImmersion (Scheme.Opens.ι U)
  have hpre : Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι U).preimage_image_eq P.1
  have e : P.1 ≤ Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) := hpre.ge
  have h_loc_3196 : (Scheme.Opens.ι U ''ᵁ P.1) ≤ U := Scheme.Opens.ι_image_le ..
  have hmono : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ (Z.subschemeι ⁻¹ᵁ U) :=
    fun x hx => h_loc_3196 hx
  have h_subset_44 : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ W := le_trans hmono hU
  have h_loc_4899 := injective_open_inclusion_app W (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) h_subset_44
  have h_loc_1231 : RingHom.ker (CommRingCat.Hom.hom
        ((ideal_sheaf_of_subscheme_open Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    have h1 := AlgebraicGeometry.Scheme.Hom.ker_apply (ideal_sheaf_of_subscheme_open Z W).subschemeι
      ⟨Scheme.Opens.ι U ''ᵁ P.1, h_loc_16706⟩
    have h2 := AlgebraicGeometry.Scheme.Hom.ker_apply (Scheme.Opens.ι W ≫ Z.subschemeι)
      ⟨Scheme.Opens.ι U ''ᵁ P.1, h_loc_16706⟩
    rw [Scheme.IdealSheafData.ker_subschemeι] at h1
    rw [← h1, ← h2, subscheme_open_ideal_eq_ker]
  have h_loc_3471 : RingHom.ker (CommRingCat.Hom.hom
        ((ideal_sheaf_of_subscheme_open Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    rw [h_loc_1231]
    ext x
    have hfac : (CommRingCat.Hom.hom
          ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) x
        = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app
            (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1))))
          ((CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) x) := by
      show (CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1) ≫
        (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)))) x = _
      rw [CommRingCat.hom_comp, RingHom.comp_apply]
    simp only [RingHom.mem_ker, hfac]
    constructor
    · intro hx
      exact h_loc_4899 (hx.trans (map_zero _).symm)
    · intro hx
      exact (congrArg _ hx).trans (map_zero _)
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((ideal_sheaf_of_subscheme_open Z W).subschemeι ∣_ U) P,
    AlgebraicGeometry.Scheme.Hom.ker_apply (Z.subschemeι ∣_ U) P,
    restricted_app_ideal_map (ideal_sheaf_of_subscheme_open Z W).subschemeι U P e,
    restricted_app_ideal_map Z.subschemeι U P e, h_loc_3471]

private theorem subsingleton_sections_empty {Y : Scheme.{u}} (V : Y.Opens)
    (hV : V = ⊥) : Subsingleton ↥(Y.presheaf.obj (Opposite.op V)) := by
  have h : CategoryTheory.Limits.IsTerminal (Y.presheaf.obj (Opposite.op V)) :=
    Y.sheaf.isTerminalOfEqEmpty hV
  exact CommRingCat.subsingleton_of_isTerminal h

theorem restrict_subscheme_open_eq_top {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U) :
    restrict_ideal_sheaf (ideal_sheaf_of_subscheme_open Z W) U = ⊤ := by
  have hnot : ∀ y : (ideal_sheaf_of_subscheme_open Z W).subscheme,
      (ideal_sheaf_of_subscheme_open Z W).subschemeι.base y ∉ U := by
    intro y hy
    have hmem : (ideal_sheaf_of_subscheme_open Z W).subschemeι.base y ∈ ((ideal_sheaf_of_subscheme_open Z W).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self y
    rw [support_subscheme_open_ideal Z W hW] at hmem
    obtain ⟨w, h_loc_7434, hw⟩ := hmem
    refine hU w h_loc_7434 ?_
    rw [hw]
    exact hy
  have hempty : ∀ _y : ((ideal_sheaf_of_subscheme_open Z W).subschemeι ⁻¹ᵁ U).toScheme, False := by
    intro y
    have h1 : (Scheme.Opens.ι ((ideal_sheaf_of_subscheme_open Z W).subschemeι ⁻¹ᵁ U)).base y ∈
        ((ideal_sheaf_of_subscheme_open Z W).subschemeι ⁻¹ᵁ U : Set (ideal_sheaf_of_subscheme_open Z W).subscheme) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self y
    exact hnot _ h1
  have h_loc_21600 : ∀ O : (((ideal_sheaf_of_subscheme_open Z W).subschemeι ⁻¹ᵁ U).toScheme).Opens, O = ⊥ := by
    intro O
    refine le_antisymm ?_ bot_le
    intro y _
    exact (hempty y).elim
  have h_loc_14457 : QuasiCompact ((ideal_sheaf_of_subscheme_open Z W).subschemeι ∣_ U) := by
    refine ⟨fun O _ _ => ?_⟩
    have hE : (⇑((ideal_sheaf_of_subscheme_open Z W).subschemeι ∣_ U).base ⁻¹' O) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      exact hempty y
    rw [hE]
    exact isCompact_empty
  rw [restrict_ideal_sheaf_eq_comap_1, comap_open_eq_restrict_ker (ideal_sheaf_of_subscheme_open Z W) U]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have exists_det_difference_representation : RingHom.ker (CommRingCat.Hom.hom
      (((ideal_sheaf_of_subscheme_open Z W).subschemeι ∣_ U).app V.1)) = ⊤ := by
    have := subsingleton_sections_empty
      (((ideal_sheaf_of_subscheme_open Z W).subschemeι ∣_ U) ⁻¹ᵁ V.1) (h_loc_21600 _)
    rw [Ideal.eq_top_iff_one, RingHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((ideal_sheaf_of_subscheme_open Z W).subschemeι ∣_ U) V, exists_det_difference_representation]
  simp

theorem exists_open_preimage_le {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (x : X)
    (hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ (Z.subschemeι ⁻¹ᵁ U) ≤ W := by
  have hind : Topology.IsInducing ⇑Z.subschemeι.base :=
    Z.subschemeι.isEmbedding.toIsInducing
  obtain ⟨t, ht, h_loc_3433⟩ := hind.isOpen_iff.mp W.isOpen
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · have hwt : w ∈ ⇑Z.subschemeι.base ⁻¹' t := by
      rw [h_loc_3433]
      exact hw
    exact hwt
  · intro y hy
    have hy' : y ∈ ⇑Z.subschemeι.base ⁻¹' t := hy
    rw [h_loc_3433] at hy'
    exact hy'

theorem exists_open_disjoint_subscheme {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (x : X)
    (hx : x ∉ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U := by
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  refine ⟨⟨(⇑Z.subschemeι.base '' (W : Set Z.subscheme))ᶜ, hclosed.isOpen_compl⟩, hx, ?_⟩
  intro w hw hmem
  exact hmem ⟨w, hw, rfl⟩

private theorem ker_subscheme_open_app {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (V : X.Opens) (hVW : (Z.subschemeι ⁻¹ᵁ V) ≤ W) :
    RingHom.ker (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V))
      = RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V)) := by
  have h_loc_4899 := injective_open_inclusion_app W (Z.subschemeι ⁻¹ᵁ V) hVW
  ext a
  have hfac : (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V)) a
      = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V)))
        ((CommRingCat.Hom.hom (Z.subschemeι.app V)) a) := by
    show (CommRingCat.Hom.hom (Z.subschemeι.app V ≫
      (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  simp only [RingHom.mem_ker, hfac]
  constructor
  · intro ha
    exact h_loc_4899 (ha.trans (map_zero _).symm)
  · intro ha
    exact (congrArg _ ha).trans (map_zero _)

private theorem exists_basic_open_regular_generator {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (s f : Γ(X, U.1)) (hf : f ∈ nonZeroDivisors Γ(X, U.1))
    (blo_104 : J.ideal U = Ideal.span {f}) :
    ∃ f' : Γ(X, X.basicOpen s), f' ∈ nonZeroDivisors Γ(X, X.basicOpen s) ∧
      J.ideal ⟨X.basicOpen s, U.2.basicOpen s⟩ = Ideal.span {f'} := by
  have is_unit_of_matrix_base_change := J.map_ideal_basicOpen U s
  rw [blo_104, Ideal.map_span, Set.image_singleton] at is_unit_of_matrix_base_change
  have := U.2.isLocalization_basicOpen s
  refine ⟨_, ?_, is_unit_of_matrix_base_change.symm⟩
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(X, X.basicOpen s) hf

private theorem one_eq_zero_of_open_eq_bot {Y : Scheme.{u}} (V : Y.Opens) (hV : V = ⊥) :
    (1 : Γ(Y, V)) = 0 := by
  have := subsingleton_sections_empty V hV
  exact Subsingleton.elim _ _

theorem ideal_condition_open_subscheme {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme))
    (int_109 : ideal_sheaf_condition_3 Z) : ideal_sheaf_condition_3 (ideal_sheaf_of_subscheme_open Z W) := by
  have h_loc_23402 : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_loc_8914 : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_loc_21162 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine h_loc_23402.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_loc_8914]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have h_loc_8839 : ∀ V : X.affineOpens, (Z.subschemeι ⁻¹ᵁ V.1) ≤ W →
      (ideal_sheaf_of_subscheme_open Z W).ideal V = Z.ideal V := by
    intro V hVW
    have h2 : RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V.1)) = Z.ideal V := by
      rw [← AlgebraicGeometry.Scheme.Hom.ker_apply Z.subschemeι V,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [subscheme_open_ideal_eq_ker, AlgebraicGeometry.Scheme.Hom.ker_apply, ker_subscheme_open_app Z W V.1 hVW, h2]
  have h_loc_21637 : ∀ V : X.affineOpens,
      ((Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ V.1) = ⊥ → (ideal_sheaf_of_subscheme_open Z W).ideal V = ⊤ := by
    intro V hbot
    rw [subscheme_open_ideal_eq_ker, AlgebraicGeometry.Scheme.Hom.ker_apply, Ideal.eq_top_iff_one,
      RingHom.mem_ker, map_one]
    exact one_eq_zero_of_open_eq_bot _ hbot
  intro x
  by_cases hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨N, h_loc_6434, h_le_6503⟩ := exists_open_preimage_le Z W x hx
    obtain ⟨U₁, f₁, h_arg_3544, hf₁, h_arg_1452⟩ := int_109 x
    have hU₁ : IsAffineOpen U₁.1 := U₁.2
    obtain ⟨s, hsN, hxs⟩ := hU₁.exists_basicOpen_le (⟨x, h_loc_6434⟩ : ↥N) h_arg_3544
    obtain ⟨f, hf, hZU⟩ := exists_basic_open_regular_generator Z U₁ s f₁ hf₁ h_arg_1452
    have hVW : (Z.subschemeι ⁻¹ᵁ (X.basicOpen s)) ≤ W := fun v wed_100 => h_le_6503 (hsN wed_100)
    refine ⟨⟨X.basicOpen s, hU₁.basicOpen s⟩, f, hxs, hf, ?_⟩
    exact (h_loc_8839 ⟨X.basicOpen s, hU₁.basicOpen s⟩ hVW).trans hZU
  · obtain ⟨N, h_loc_6434, h_arg_2070⟩ := exists_open_disjoint_subscheme Z W hW x hx
    obtain ⟨U₀, h_arg_9068⟩ : ∃ U₀ : X.affineOpens, x ∈ U₀.1 := by
      have hx' : x ∈ (⊤ : X.Opens) := Set.mem_univ x
      rw [← iSup_affineOpens_eq_top X] at hx'
      obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
      exact ⟨U₀, hU₀⟩
    have hU₀ : IsAffineOpen U₀.1 := U₀.2
    obtain ⟨s, hsN, hxs⟩ := hU₀.exists_basicOpen_le (⟨x, h_loc_6434⟩ : ↥N) h_arg_9068
    refine ⟨⟨X.basicOpen s, hU₀.basicOpen s⟩, 1, hxs, one_mem _, ?_⟩
    have hbot : (Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ (X.basicOpen s) = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro w hw
      have exists_norm_reduction : Z.subschemeι.base ((Scheme.Opens.ι W).base w) ∈ X.basicOpen s := hw
      have hmem : (Scheme.Opens.ι W).base w ∈ (W : Set Z.subscheme) := by
        rw [← Scheme.Opens.range_ι W]
        exact ⟨w, rfl⟩
      exact absurd (hsN exists_norm_reduction) (h_arg_2070 _ hmem)
    rw [Ideal.span_singleton_one]
    exact h_loc_21637 ⟨X.basicOpen s, hU₀.basicOpen s⟩ hbot

theorem closed_image_subscheme_inclusion {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
  Z.subschemeι.isClosedEmbedding.isClosedMap _ hW

def scheme_point_locus {Y : Scheme.{u}} (S : Set ↥Y) : Set ↥Y :=
  ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S}

theorem mem_component_union {Y : Scheme.{u}} (S : Set ↥Y) (y : ↥Y) :
    y ∈ scheme_point_locus S ↔ ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ T ⊆ S := by
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

def inverse_image_locus {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) : Set ↥Y :=
  scheme_point_locus (⇑f.base ⁻¹' S)

theorem component_union_eq_sunion {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) :
    inverse_image_locus f S = ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ ⇑f.base '' T ⊆ S} := by
  unfold inverse_image_locus scheme_point_locus
  apply congrArg Set.sUnion
  ext T
  simp only [Set.mem_ofPred_eq, Set.image_subset_iff]

theorem mem_component_preimage_iff {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) (y : ↥Y) :
    y ∈ inverse_image_locus f S ↔
      ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ ⇑f.base '' T ⊆ S := by
  rw [component_union_eq_sunion]
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

private theorem irreducible_component_subset_of_inter
    {Y : Scheme.{u}} (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T)
    {T' : Set ↥Y} (hT' : T' ∈ irreducibleComponents ↥Y) {y z : ↥Y}
    (hz : z ∈ irreducibleComponent y) (hle_100 : z ∈ T') :
    irreducibleComponent y ⊆ T' := by
  have hCopen : IsOpen (irreducibleComponent y) :=
    hY _ (irreducibleComponent_mem_irreducibleComponents y)
  have h_loc_16356 : IsClosed (irreducibleComponent y) := isClosed_irreducibleComponent
  have hsub : T' ⊆ irreducibleComponent y := by
    by_contra hcon
    obtain ⟨w, h_loc_10541, h_loc_23529⟩ := Set.not_subset.mp hcon
    obtain ⟨v, -, hv1, polynomial_span_condition_holds⟩ := hT'.1.2 (irreducibleComponent y) (irreducibleComponent y)ᶜ
      hCopen h_loc_16356.isOpen_compl ⟨z, hle_100, hz⟩ ⟨w, h_loc_10541, h_loc_23529⟩
    exact polynomial_span_condition_holds hv1
  exact hT'.2 isIrreducible_irreducibleComponent hsub

theorem is_clopen_component_union {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsClopen (scheme_point_locus S) := by
  have hopen : IsOpen (scheme_point_locus S) := by
    show IsOpen (⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S})
    exact isOpen_sUnion fun T hT => hY T hT.1
  have hclosed : IsClosed (scheme_point_locus S) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨irreducibleComponent y, ?_, hY _ (irreducibleComponent_mem_irreducibleComponents y),
      mem_irreducibleComponent⟩
    intro z hz h_mem_158
    obtain ⟨T', hT', hle_100, hTS⟩ := (mem_component_union S z).mp h_mem_158
    exact hy ((mem_component_union S y).mpr
      ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y,
        mem_irreducibleComponent,
        fun a ha => hTS (irreducible_component_subset_of_inter hY hT' hz hle_100 ha)⟩)
  constructor <;> assumption

theorem is_open_component_union {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsOpen (scheme_point_locus S) :=
  (is_clopen_component_union hY S).isOpen

theorem is_clopen_component_preimage {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsClopen (inverse_image_locus f S) :=
  is_clopen_component_union hY _

theorem is_open_component_preimage {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsOpen (inverse_image_locus f S) :=
  (is_clopen_component_preimage hY f S).isOpen

private theorem exists_greatest_irreducible_subset {Y : Scheme.{u}} (x : ↥Y)
    (hdom : IsDomain (Y.presheaf.stalk x)) :
    ∃ G : Set ↥Y, IsIrreducible G ∧ x ∈ G ∧
      ∀ S : Set ↥Y, IsIrreducible S → x ∈ S → S ⊆ G := by
  have := hdom
  have : IrreducibleSpace ↥(Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk x)))
  have hcont : Continuous ⇑(Y.fromSpecStalk x).base := (Y.fromSpecStalk x).continuous
  have hrange : Set.range ⇑(Y.fromSpecStalk x).base = {y : ↥Y | y ⤳ x} :=
    Scheme.range_fromSpecStalk (X := Y) (x := x)
  have hirr : IsIrreducible (Set.range ⇑(Y.fromSpecStalk x).base) := by
    have h1 : IsIrreducible (⇑(Y.fromSpecStalk x).base ''
        (Set.univ : Set ↥(Spec (Y.presheaf.stalk x)))) :=
      (IrreducibleSpace.isIrreducible_univ ↥(Spec (Y.presheaf.stalk x))).image _
        hcont.continuousOn
    rwa [Set.image_univ] at h1
  refine ⟨closure (Set.range ⇑(Y.fromSpecStalk x).base), hirr.closure, ?_, ?_⟩
  · refine subset_closure ?_
    rw [hrange]
    exact specializes_rfl
  · intro S hS hxS
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hS.closure isClosed_closure
    have h_loc_11991 : closure ({ξ} : Set ↥Y) = closure S := hξ
    have h_mem_1407 : x ∈ closure ({ξ} : Set ↥Y) := by
      rw [h_loc_11991]
      exact subset_closure hxS
    have h_mem_1479 : ξ ∈ Set.range ⇑(Y.fromSpecStalk x).base := by
      rw [hrange]
      exact specializes_iff_mem_closure.mpr h_mem_1407
    have h2 : closure ({ξ} : Set ↥Y) ⊆ closure (Set.range ⇑(Y.fromSpecStalk x).base) :=
      closure_mono (Set.singleton_subset_iff.mpr h_mem_1479)
    intro z hz
    apply h2
    rw [h_loc_11991]
    exact subset_closure hz

private theorem exists_irreducible_neighborhood_relation {α : Type u} [TopologicalSpace α] [NoetherianSpace α]
    (a : α) :
    ∃ W : Set α, IsOpen W ∧ a ∈ W ∧
      ∀ b ∈ W, ∃ C : Set α, IsIrreducible C ∧ a ∈ C ∧ b ∈ C := by
  have hfin : {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}.Finite :=
    Set.Finite.subset NoetherianSpace.finite_irreducibleComponents (fun C hC => hC.1)
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C) :=
    hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)
  refine ⟨(⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C)ᶜ,
    nonvanishing_on_closed_ball_of_frequently.isOpen_compl, ?_, ?_⟩
  · intro hmem
    obtain ⟨C, hC, complex_structure_intertwine_map⟩ := Set.mem_iUnion₂.mp hmem
    exact hC.2 complex_structure_intertwine_map
  · intro b hb
    refine ⟨irreducibleComponent b, isIrreducible_irreducibleComponent, ?_,
      mem_irreducibleComponent⟩
    by_contra hnot
    exact hb (Set.mem_iUnion₂.mpr ⟨irreducibleComponent b,
      ⟨irreducibleComponent_mem_irreducibleComponents b, hnot⟩, mem_irreducibleComponent⟩)

theorem is_open_irreducible_component {Y : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (T : Set ↥Y) (hT : T ∈ irreducibleComponents ↥Y) : IsOpen T := by
  rw [isOpen_iff_forall_mem_open]
  intro x h_loc_6446
  obtain ⟨G, h_arg_9219, h_loc_22605, h_arg_10501⟩ :=
    exists_greatest_irreducible_subset x (stalk_is_domain_of_smooth p x)
  have h_loc_5913 : G ⊆ T := hT.2 h_arg_9219 (h_arg_10501 T hT.1 h_loc_6446)
  obtain ⟨U, hxU⟩ : ∃ U : Y.affineOpens, x ∈ U.1 := by
    have hx' : x ∈ (⊤ : Y.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top Y] at hx'
    obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
    exact ⟨U₀, hU₀⟩
  have : IsNoetherianRing (Y.presheaf.obj (Opposite.op (U.1 : Y.Opens))) :=
    IsLocallyNoetherian.component_noetherian U
  have hns : NoetherianSpace (U.1 : Set ↥Y) :=
    AlgebraicGeometry.noetherianSpace_of_isAffineOpen U.1 U.2
  have h_loc_4638 : x ∈ (U.1 : Set ↥Y) := hxU
  obtain ⟨W, h_loc_17507, hxW, h_arg_6170⟩ := exists_irreducible_neighborhood_relation (⟨x, h_loc_4638⟩ : ↥(U.1 : Set ↥Y))
  have hUopen : IsOpen (U.1 : Set ↥Y) := U.1.2
  refine ⟨(Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' W, ?_,
    hUopen.isOpenMap_subtype_val W h_loc_17507, ⟨⟨x, h_loc_4638⟩, hxW, rfl⟩⟩
  rintro y ⟨y', hy', rfl⟩
  obtain ⟨C, h_loc_18062, hxC, h_loc_14410⟩ := h_arg_6170 y' hy'
  have h_loc_2541 : IsIrreducible ((Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C) :=
    h_loc_18062.image _ continuous_subtype_val.continuousOn
  have hxim : x ∈ (Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C := ⟨⟨x, h_loc_4638⟩, hxC, rfl⟩
  exact h_loc_5913 (h_arg_10501 _ h_loc_2541 hxim ⟨y', h_loc_14410, rfl⟩)

theorem is_clopen_component_union_1 {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsClopen (inverse_image_locus f S) :=
  is_clopen_component_preimage (fun T hT => is_open_irreducible_component p T hT) f S

theorem is_open_component_preimage_of_smooth {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsOpen (inverse_image_locus f S) :=
  (is_clopen_component_union_1 p f S).isOpen

private theorem map_non_zero_divisor_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) {f : R} (hf : f ∈ nonZeroDivisors R) :
    φ f ∈ nonZeroDivisors S := by
  have hfR : ∀ z : R, z * f = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hf).2
  have main : ∀ y : S, y * φ f = 0 → y = 0 := by
    intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    have h0 : φ (z * f) = φ 0 := by
      rw [map_mul, hy, map_zero]
    have h1 : z * f = 0 := hφ.1 h0
    rw [hfR z h1, map_zero]
  have main' : ∀ y : S, φ f * y = 0 → y = 0 := by
    intro y hy
    refine main y ?_
    rw [mul_comm]
    exact hy
  exact mem_nonZeroDivisors_iff.mpr ⟨main', main⟩

private theorem image_top_hom_of_le {X : Scheme.{u}} (V A : X.Opens) (h_loc_752 : A ≤ V) :
    X.homOfLE h_loc_752 ''ᵁ (⊤ : A.toScheme.Opens) = Scheme.Opens.ι V ⁻¹ᵁ A := by
  have h_loc_13633 : X.homOfLE h_loc_752 ≫ Scheme.Opens.ι V = Scheme.Opens.ι A := by simp
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w : A.toScheme, (Scheme.Opens.ι V).base ((X.homOfLE h_loc_752).base w)
      = (Scheme.Opens.ι A).base w := by
    intro w
    have h := congrArg (fun m : A.toScheme ⟶ X => ⇑m.base w) h_loc_13633
    exact h
  have hcomp : ⇑(Scheme.Opens.ι V).base ∘ ⇑(X.homOfLE h_loc_752).base
      = ⇑(Scheme.Opens.ι A).base := funext exists_ad_nilpotent_eigenvector_of_row_pairings
  have hinj : Function.Injective ⇑(Scheme.Opens.ι V).base :=
    (Scheme.Opens.ι V).isEmbedding.injective
  refine le_antisymm ?_ ?_
  · rintro z ⟨w, -, rfl⟩
    have hmem : (Scheme.Opens.ι A).base w ∈ (A : Set X) := by
      rw [← Scheme.Opens.range_ι A]
      exact Set.mem_range_self w
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings w] at hmem
    exact hmem
  · intro z hz
    have hrange : ⇑(Scheme.Opens.ι V).base '' Set.range ⇑(X.homOfLE h_loc_752).base = (A : Set X) := by
      rw [← Set.range_comp, hcomp, Scheme.Opens.range_ι]
    have h_analytic_18 : (Scheme.Opens.ι V).base z ∈ (A : Set X) := hz
    rw [← hrange] at h_analytic_18
    obtain ⟨z', ⟨w, hw⟩, h_loc_20426⟩ := h_analytic_18
    refine ⟨w, trivial, ?_⟩
    refine hinj ?_
    exact (congrArg (⇑(Scheme.Opens.ι V).base) hw).trans h_loc_20426

private theorem affine_preimage_open_inclusion {X : Scheme.{u}} (V A : X.Opens)
    (hA : IsAffineOpen A) (h_loc_752 : A ≤ V) :
    IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ A) := by
  have : IsAffine A.toScheme := hA
  have htop : IsAffineOpen (⊤ : A.toScheme.Opens) := by apply isAffineOpen_top
  have h1 : IsAffineOpen (X.homOfLE h_loc_752 ''ᵁ (⊤ : A.toScheme.Opens)) :=
    htop.image_of_isOpenImmersion (X.homOfLE h_loc_752)
  rwa [image_top_hom_of_le V A h_loc_752] at h1

private theorem comap_open_ideal_apply {X : Scheme.{u}} (K : X.IdealSheafData) (V : X.Opens)
    (P : V.toScheme.affineOpens) (O : X.Opens) (hO : IsAffineOpen O)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ O) (h_loc_12228 : Scheme.Opens.ι V ''ᵁ P.1 = O) :
    (K.comap (Scheme.Opens.ι V)).ideal P =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) O P.1 e))
        (K.ideal ⟨O, hO⟩) := by
  subst h_loc_12228
  have : QuasiCompact (K.subschemeι ∣_ V) := inferInstance
  have h1 : K.ideal ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (Scheme.Opens.ι V ''ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι
        ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩, Scheme.IdealSheafData.ker_subschemeι]
  rw [comap_open_eq_restrict_ker K V,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ∣_ V) P,
    restricted_app_ideal_map K.subschemeι V P e, h1]

private theorem ideal_condition_restrict {X : Scheme.{u}} (K : X.IdealSheafData)
    (hK : ideal_sheaf_condition_3 K) (V : X.Opens) :
    ideal_sheaf_condition_3 (K.comap (Scheme.Opens.ι V)) := by
  intro x
  obtain ⟨Q, hxQ⟩ : ∃ Q : V.toScheme.affineOpens, x ∈ Q.1 := by
    have hx' : x ∈ (⊤ : V.toScheme.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top V.toScheme] at hx'
    obtain ⟨Q, hQ⟩ := Opens.mem_iSup.mp hx'
    exact ⟨Q, hQ⟩
  obtain ⟨U₁, f₁, h_arg_3562, hf₁, h_arg_3343⟩ := hK ((Scheme.Opens.ι V).base x)
  have h_mem_748 : (Scheme.Opens.ι V).base x ∈ Scheme.Opens.ι V ''ᵁ Q.1 := ⟨x, hxQ, rfl⟩
  obtain ⟨s, h_arg_4705, uniform_points_of_torsion_orbit_sum⟩ := U₁.2.exists_basicOpen_le
    (⟨(Scheme.Opens.ι V).base x, h_mem_748⟩ : ↥(Scheme.Opens.ι V ''ᵁ Q.1)) h_arg_3562
  obtain ⟨f, hf, h_arg_5140⟩ := exists_basic_open_regular_generator K U₁ s f₁ hf₁ h_arg_3343
  have h_loc_752 : X.basicOpen s ≤ V := le_trans h_arg_4705 (Scheme.Opens.ι_image_le ..)
  have hP : IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) :=
    affine_preimage_open_inclusion V (X.basicOpen s) (U₁.2.basicOpen s) h_loc_752
  have h_loc_11216 : Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) = X.basicOpen s :=
    open_image_preimage_eq_1 V (X.basicOpen s) h_loc_752
  have hbij := AlgebraicGeometry.IsOpenImmersion.sections_map_bijective_of_image_eq (Scheme.Opens.ι V)
    (X.basicOpen s) (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl h_loc_11216
  refine ⟨⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩,
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) (X.basicOpen s)
      (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl)) f, uniform_points_of_torsion_orbit_sum, ?_, ?_⟩
  · exact map_non_zero_divisor_of_bijective _ hbij hf
  · rw [comap_open_ideal_apply K V ⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩ (X.basicOpen s)
      (U₁.2.basicOpen s) le_rfl h_loc_11216, h_arg_5140, Ideal.map_span, Set.image_singleton]

theorem ideal_condition_restrict_2 {X X' : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : ideal_morphism_condition π Z) (U : X.Opens) :
    ideal_morphism_condition (π ∣_ U) (restrict_ideal_sheaf Z U) := by
  have hcomap : (restrict_ideal_sheaf Z U).comap (π ∣_ U)
      = (Z.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ U)) := by
    rw [restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  refine And.intro ?_ ?_
  · rw [hcomap]
    exact ideal_condition_restrict (Z.comap π) h.1 (π ⁻¹ᵁ U)
  · intro W g hg
    have hg' : ideal_sheaf_condition_3 (Z.comap (g ≫ Scheme.Opens.ι U)) := by
      rw [Scheme.IdealSheafData.comap_comp, ← restrict_ideal_sheaf_eq_comap_1]
      exact hg
    obtain ⟨t, ht, htu⟩ := h.2 W (g ≫ Scheme.Opens.ι U) hg'
    have ht' : t ≫ π = g ≫ Scheme.Opens.ι U := ht
    have hrange : Set.range ⇑t.base ⊆ Set.range ⇑(Scheme.Opens.ι (π ⁻¹ᵁ U)).base := by
      rw [Scheme.Opens.range_ι]
      rintro z ⟨w, rfl⟩
      have hr : (g ≫ Scheme.Opens.ι U).base w ∈ Set.range ⇑(Scheme.Opens.ι U).base :=
        Set.mem_range_self _
      rw [Scheme.Opens.range_ι, ← ht'] at hr
      simpa using hr
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange ≫ (π ∣_ U) = g
      rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc, morphismRestrict_ι,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact ht'
    · intro y hy
      have hy' : y ≫ (π ∣_ U) = g := hy
      have field_condition_of_dehomogenization_1 : y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U) = t := by
        refine htu _ ?_
        show (y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U)) ≫ π = g ≫ Scheme.Opens.ι U
        rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']
      show y = IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange
      rw [← cancel_mono (Scheme.Opens.ι (π ⁻¹ᵁ U)), field_condition_of_dehomogenization_1, IsOpenImmersion.lift_fac]

private theorem comap_span_non_zero_divisor {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (hψ : Function.Bijective ψ) (t : S) (ht : t ∈ nonZeroDivisors S) :
    ∃ u : R, u ∈ nonZeroDivisors R ∧ Ideal.comap ψ (Ideal.span {t}) = Ideal.span {u} := by
  obtain ⟨u, hu⟩ := hψ.2 t
  obtain ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩ := mem_nonZeroDivisors_iff.mp ht
  refine ⟨u, ?_, ?_⟩
  · refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro a ha
      have h' : t * ψ a = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := mem_base_of_mem_dvr_localizations (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
    · intro a ha
      have h' : ψ a * t = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := height_pair_one (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
  · refine le_antisymm ?_ ?_
    · intro a ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', rfl⟩ := hψ.2 c
      rw [Ideal.mem_span_singleton]
      refine ⟨c', hψ.1 ?_⟩
      rw [map_mul, hu]
      exact hc
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hu]
      exact Ideal.mem_span_singleton_self t

private theorem inv_base_apply {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (x : A) :
    (inv φ).base (φ.base x) = x := by
  have h2 : (φ ≫ inv φ).base x = (𝟙 A : A ⟶ A).base x := by rw [IsIso.hom_inv_id]
  exact h2

private theorem iso_apply_inverse {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (y : B) :
    φ.base ((inv φ).base y) = y := by
  have h2 : (inv φ ≫ φ).base y = (𝟙 B : B ⟶ B).base y := by rw [IsIso.inv_hom_id]
  exact h2

private theorem affine_preimage_of_le_range {A Y : Scheme.{u}} (f : A ⟶ Y)
    [IsOpenImmersion f] (O : Y.Opens) (hO : IsAffineOpen O)
    (hle : O ≤ Scheme.Hom.opensRange f) : IsAffineOpen (f ⁻¹ᵁ O) := by
  have : IsOpenImmersion (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) := inferInstance
  have hr : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
      = Set.range ⇑(Scheme.Opens.ι O).base := by
    have h1 : Set.range ⇑(Scheme.Opens.ι O).base = (O : Set Y) := Scheme.Opens.range_ι O
    have h2 : ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
        = ⇑f.base ∘ ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := rfl
    rw [h1, h2, Set.range_comp, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_of_subset (fun y hy => hle hy)
  have e := IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) (Scheme.Opens.ι O) hr
  have : IsAffine O.toScheme := hO
  have : IsOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) := inferInstance
  have h_loc_2541 : (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) ''ᵁ (⊤ : O.toScheme.Opens) = f ⁻¹ᵁ O := by
    refine le_antisymm ?_ ?_
    · rintro z ⟨y, -, rfl⟩
      have h3 : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base = ((f ⁻¹ᵁ O) : Set A) :=
        Scheme.Opens.range_ι (f ⁻¹ᵁ O)
      have h4 : (Scheme.Opens.ι (f ⁻¹ᵁ O)).base ((inv e.hom).base y)
          ∈ Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := ⟨(inv e.hom).base y, rfl⟩
      rw [h3] at h4
      exact h4
    · intro z hz
      refine ⟨e.hom.base (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)), trivial, ?_⟩
      exact congrArg (fun w : ↥(f ⁻¹ᵁ O) => (w : ↥A))
        (inv_base_apply e.hom (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)))
  have htop : IsAffineOpen (⊤ : O.toScheme.Opens) := isAffineOpen_top _
  have hres := htop.image_of_isOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O))
  rwa [h_loc_2541] at hres

private theorem comap_iso_eq_subscheme_ker {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] : K.comap φ = (K.subschemeι ≫ inv φ).ker := by
  have h_exists_120 : (K.subschemeι ≫ inv φ) ≫ φ = 𝟙 K.subscheme ≫ K.subschemeι := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hfst := Limits.pullback.lift_fst (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_exists_120
  have hsnd := Limits.pullback.lift_snd (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_exists_120
  have : IsIso (Limits.pullback.lift (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_exists_120) := by
    refine ⟨⟨Limits.pullback.snd φ K.subschemeι, hsnd, ?_⟩⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst, ← Category.assoc, ← Limits.pullback.condition,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hsnd, Category.comp_id, Category.id_comp]
  rw [comap_eq_pullback_ker φ K, ← hfst, Scheme.Hom.ker_comp_of_isIso]

private theorem comap_iso_ideal_apply {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] (P : A.affineOpens) (Q : B.Opens) (h_loc_16706 : IsAffineOpen Q)
    (h_mem_608 : Q ≤ inv φ ⁻¹ᵁ P.1) (hQ : inv φ ⁻¹ᵁ P.1 = Q) :
    (K.comap φ).ideal P
      = Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) P.1 Q h_mem_608))
          (K.ideal ⟨Q, h_loc_16706⟩) := by
  subst hQ
  have : QuasiCompact (K.subschemeι ≫ inv φ) := inferInstance
  have happ : Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) h_mem_608 = (inv φ).app P.1 :=
    (Scheme.Hom.app_eq_appLE (inv φ)).symm
  have hfac : ∀ a, (CommRingCat.Hom.hom ((K.subschemeι ≫ inv φ).app P.1)) a
      = (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1)))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) h_mem_608)) a) := by
    intro a
    rw [happ]
    show (CommRingCat.Hom.hom ((inv φ).app P.1 ≫ K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  have h_loc_13616 : K.ideal ⟨inv φ ⁻¹ᵁ P.1, h_loc_16706⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι ⟨inv φ ⁻¹ᵁ P.1, h_loc_16706⟩,
      Scheme.IdealSheafData.ker_subschemeι]
  rw [comap_iso_eq_subscheme_ker K φ,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ≫ inv φ) P, h_loc_13616]
  refine Ideal.ext fun a => ?_
  constructor
  · intro ha
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [← hfac a]
    exact RingHom.mem_ker.mp ha
  · intro ha
    refine RingHom.mem_ker.mpr ?_
    rw [hfac a]
    exact RingHom.mem_ker.mp (Ideal.mem_comap.mp ha)

private theorem ideal_condition_comap_iso {A B : Scheme.{u}} (K : B.IdealSheafData)
    (hK : ideal_sheaf_condition_3 K) (φ : A ⟶ B) [IsIso φ] :
    ideal_sheaf_condition_3 (K.comap φ) := by
  intro x
  obtain ⟨O, t, h_loc_13692, ht, h_loc_11628⟩ := hK (φ.base x)
  have hsurj : O.1 ≤ Scheme.Hom.opensRange φ := by
    intro y _
    exact ⟨(inv φ).base y, iso_apply_inverse φ y⟩
  have h_loc_25050 : IsAffineOpen (φ ⁻¹ᵁ O.1) :=
    affine_preimage_of_le_range φ O.1 O.2 hsurj
  have hpre : inv φ ⁻¹ᵁ (φ ⁻¹ᵁ O.1) = O.1 := by
    refine le_antisymm ?_ ?_
    · intro y hy
      have hy' : φ.base ((inv φ).base y) ∈ O.1 := hy
      rwa [iso_apply_inverse φ y] at hy'
    · intro y hy
      show φ.base ((inv φ).base y) ∈ O.1
      rw [iso_apply_inverse φ y]
      exact hy
  have h_loc_2541 : inv φ ''ᵁ O.1 = φ ⁻¹ᵁ O.1 := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      show φ.base ((inv φ).base z) ∈ O.1
      rw [iso_apply_inverse φ z]
      exact hz
    · intro y hy
      exact ⟨φ.base y, hy, inv_base_apply φ y⟩
  have : IsOpenImmersion (inv φ) := inferInstance
  have hbij := AlgebraicGeometry.IsOpenImmersion.sections_map_bijective_of_image_eq (inv φ)
    (φ ⁻¹ᵁ O.1) O.1 hpre.ge h_loc_2541
  obtain ⟨u, hu, hlo_136⟩ := comap_span_non_zero_divisor
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) (φ ⁻¹ᵁ O.1) O.1 hpre.ge)) hbij t ht
  refine ⟨⟨φ ⁻¹ᵁ O.1, h_loc_25050⟩, u, h_loc_13692, hu, ?_⟩
  rw [comap_iso_ideal_apply K φ ⟨φ ⁻¹ᵁ O.1, h_loc_25050⟩ O.1 O.2 hpre.ge hpre, h_loc_11628, hlo_136]

private theorem ideal_condition_comap_open_immersion {A Y : Scheme.{u}}
    (K : Y.IdealSheafData) (hK : ideal_sheaf_condition_3 K) (f : A ⟶ Y) [IsOpenImmersion f] :
    ideal_sheaf_condition_3 (K.comap f) := by
  have h1 : (K.comap (Scheme.Opens.ι f.opensRange)).comap f.isoOpensRange.hom = K.comap f := by
    rw [← Scheme.IdealSheafData.comap_comp, f.isoOpensRange_hom_ι]
  rw [← h1]
  exact ideal_condition_comap_iso (K.comap (Scheme.Opens.ι f.opensRange))
    (ideal_condition_restrict K hK f.opensRange) f.isoOpensRange.hom

theorem ideal_condition_pullback_open {X X' V : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : ideal_morphism_condition π Z) (j : V ⟶ X) [IsOpenImmersion j] :
    ideal_morphism_condition (Limits.pullback.snd π j) (Z.comap j) := by
  obtain ⟨h_loc_21380, huniv⟩ := h
  refine ⟨?_, ?_⟩
  · have hcomp : (Z.comap j).comap (Limits.pullback.snd π j)
        = (Z.comap π).comap (Limits.pullback.fst π j) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Limits.pullback.condition]
    rw [hcomp]
    exact ideal_condition_comap_open_immersion (Z.comap π) h_loc_21380
      (Limits.pullback.fst π j)
  · intro W g hg
    have hg' : ideal_sheaf_condition_3 (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨m, hm, h_arg_12141⟩ := huniv W (g ≫ j) hg'
    refine ⟨Limits.pullback.lift m g hm, Limits.pullback.lift_snd m g hm, ?_⟩
    intro k hk
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Limits.pullback.lift_fst]
      refine h_arg_12141 _ ?_
      show (k ≫ Limits.pullback.fst π j) ≫ π = g ≫ j
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hk]
    · rw [Limits.pullback.lift_snd]
      exact hk

end SchemeGeometry_7

end
