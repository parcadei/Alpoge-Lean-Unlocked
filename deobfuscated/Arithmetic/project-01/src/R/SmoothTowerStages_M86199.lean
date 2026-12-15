import Mathlib
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.SmoothCompOfCenterCondition_M40120
import R.LaurentCoefficientBound_M09965
import R.BlowupChartCoordinateApply_M68617
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.PlacesOverSamePlace_M49179
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.CartesianSchemeTowerMap_M00782
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

variable {A B C : Scheme.{u}}

def open_image_of_restriction (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) : B.Opens :=
  ⟨Set.range ⇑(W.ι ≫ γ).base, by
    have := h
    exact IsOpenImmersion.isOpen_range _⟩

theorem mem_open_image_iff (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (b : ↥B) : b ∈ open_image_of_restriction γ W h ↔ ∃ w : W.toScheme, (W.ι ≫ γ).base w = b :=
  Iff.rfl

theorem range_restriction_eq_range_inclusion (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    Set.range ⇑(W.ι ≫ γ).base = Set.range ⇑(open_image_of_restriction γ W h).ι.base :=
  (Scheme.Opens.range_ι (open_image_of_restriction γ W h)).symm

noncomputable def iso_open_image (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    W.toScheme ≅ (open_image_of_restriction γ W h).toScheme :=
  letI : IsOpenImmersion (W.ι ≫ γ) := h
  IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (open_image_of_restriction γ W h).ι (range_restriction_eq_range_inclusion γ W h)

theorem iso_open_image_hom_comp_inclusion (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (iso_open_image γ W h).hom ≫ (open_image_of_restriction γ W h).ι = W.ι ≫ γ := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  have hsub : Set.range ⇑(W.ι ≫ γ).base ⊆ Set.range ⇑(open_image_of_restriction γ W h).ι.base := by
    intro x hx
    rw [← range_restriction_eq_range_inclusion γ W h]
    exact hx
  exact IsOpenImmersion.lift_fac (open_image_of_restriction γ W h).ι (W.ι ≫ γ) hsub

theorem open_image_iso_inv_comp_1 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (iso_open_image γ W h).inv ≫ W.ι ≫ γ = (open_image_of_restriction γ W h).ι := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  show (IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (open_image_of_restriction γ W h).ι
      (range_restriction_eq_range_inclusion γ W h)).inv ≫ W.ι ≫ γ = (open_image_of_restriction γ W h).ι
  simp

theorem open_image_iso_comp_assoc (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (iso_open_image γ W h).hom ≫ (open_image_of_restriction γ W h).ι ≫ f = W.ι ≫ γ ≫ f := by
  rw [← Category.assoc, iso_open_image_hom_comp_inclusion, Category.assoc]

theorem open_image_iso_inv_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (iso_open_image γ W h).inv ≫ W.ι ≫ γ ≫ f = (open_image_of_restriction γ W h).ι ≫ f := by
  have key : (iso_open_image γ W h).inv ≫ W.ι ≫ γ = (open_image_of_restriction γ W h).ι := by
    rw [← iso_open_image_hom_comp_inclusion γ W h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h_loc_20502 : (iso_open_image γ W h).inv ≫ W.ι ≫ γ ≫ f
      = ((iso_open_image γ W h).inv ≫ W.ι ≫ γ) ≫ f := by
    simp only [Category.assoc]
  rw [h_loc_20502, key]

theorem morphism_condition_of_open_immersion (γ : A ⟶ B) [IsOpenImmersion γ] :
    SchemeConstructions_1.cubic_splitting_scheme_morphism_condition γ := by
  intro x
  refine ⟨⊤, ?_, ?_⟩
  · trivial
  · infer_instance

theorem morphism_condition_iso_comp {A' : Scheme.{u}} (e : A' ≅ A) (γ : A ⟶ B)
    (h : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition γ) :
    SchemeConstructions_1.cubic_splitting_scheme_morphism_condition (e.hom ≫ γ) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h (e.hom.base x)
  have h_loc_9624 : IsOpenImmersion (U.ι ≫ γ) := hU
  have h_loc_16264 : IsOpenImmersion (U.ι ≫ e.inv) := inferInstance
  refine ⟨open_image_of_restriction e.inv U h_loc_16264, ?_, ?_⟩
  · have hmem : e.hom.base x ∈ Set.range ⇑U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨u, hu⟩ := hmem
    refine (mem_open_image_iff e.inv U h_loc_16264 x).mpr ⟨u, ?_⟩
    have hc : (U.ι ≫ e.inv).base u = e.inv.base (U.ι.base u) := by simp
    have h1 : (e.hom ≫ e.inv).base x = e.inv.base (e.hom.base x) := by simp
    have h2 : (𝟙 A' : A' ⟶ A').base x = x := by simp
    have h0 : (e.hom ≫ e.inv).base x = (𝟙 A' : A' ⟶ A').base x := by rw [e.hom_inv_id]
    rw [hc, hu, ← h1, h0, h2]
  · have hlo_102 : (open_image_of_restriction e.inv U h_loc_16264).ι ≫ e.hom ≫ γ
        = (iso_open_image e.inv U h_loc_16264).inv ≫ U.ι ≫ γ := by
      rw [← open_image_iso_inv_comp_1 e.inv U h_loc_16264]
      simp
    rw [hlo_102]
    have : IsOpenImmersion (iso_open_image e.inv U h_loc_16264).inv := inferInstance
    infer_instance

theorem mem_restricted_open_image (γ : A ⟶ B)
    (hγ : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition γ) [AlgebraicGeometry.Surjective γ]
    (b : ↥B) :
    ∃ (U : A.Opens) (hU : IsOpenImmersion (U.ι ≫ γ)), b ∈ open_image_of_restriction γ U hU := by
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) b
  obtain ⟨U, haU, hU⟩ := hγ a
  have hmem : a ∈ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haU
  obtain ⟨w, hw⟩ := hmem
  refine ⟨U, hU, (mem_open_image_iff γ U hU b).mpr ⟨w, ?_⟩⟩
  have h1 : (U.ι ≫ γ).base w = γ.base (U.ι.base w) := by simp
  rw [h1, hw, ha]

private theorem le_of_map_le_of_left_inverse {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (ψ' : S →+* R) (hinv : ∀ x, ψ' (ψ x) = x) {A C : Ideal R}
    (hle : A.map ψ ≤ C.map ψ) : A ≤ C := by
  intro a ha
  have h1 : ψ a ∈ C.map ψ := hle (Ideal.mem_map_of_mem ψ ha)
  have h2 : ψ' (ψ a) ∈ (C.map ψ).map ψ' := Ideal.mem_map_of_mem ψ' h1
  rw [hinv a, Ideal.map_map] at h2
  have h3 : ψ'.comp ψ = RingHom.id R := RingHom.ext hinv
  rw [h3, Ideal.map_id] at h2
  exact h2

private theorem span_eq_top_of_basic_open_cover_1 {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (S : Set Γ(X, V))
    (hcov : ∀ x : ↥X, x ∈ V → ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, V))) ?_
  intro x hx
  obtain ⟨f, bracket_cartan_lowering, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, bracket_cartan_lowering⟩, hxf⟩

private theorem comap_le_of_open_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    {V W : X.Opens} (hVW : V ≤ W) (hIJ : I.comap W.ι ≤ J.comap W.ι) :
    I.comap V.ι ≤ J.comap V.ι := by
  have hsub : Set.range ⇑V.ι.base ⊆ Set.range ⇑W.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hVW
  have hfac : IsOpenImmersion.lift W.ι V.ι hsub ≫ W.ι = V.ι :=
    IsOpenImmersion.lift_fac W.ι V.ι hsub
  have h1 : (I.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = I.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  have h2 : (J.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = J.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  rw [← h1, ← h2]
  exact Scheme.IdealSheafData.comap_mono _ hIJ

private theorem ideal_le_of_comap_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.affineOpens)
    (hc : I.comap (V : X.Opens).ι ≤ J.comap (V : X.Opens).ι) :
    I.ideal V ≤ J.ideal V := by
  have : IsAffine (V : X.Opens).toScheme := V.2
  have h_loc_19655 : IsAffineOpen ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) := by
    rw [Scheme.Opens.ι_image_top]
    exact V.2
  have e : (⊤ : (V : X.Opens).toScheme.Opens)
      ≤ (V : X.Opens).ι ⁻¹ᵁ ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have hV : V = (⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_loc_19655⟩ : X.affineOpens) :=
    Subtype.ext (Scheme.Opens.ι_image_top _).symm
  have hI := Scheme.IdealSheafData.comap_ideal_affine I (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_loc_19655⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have blo_104 := Scheme.IdealSheafData.comap_ideal_affine J (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_loc_19655⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hle : (I.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
      ≤ (J.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ :=
    hc ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
  rw [hI, blo_104] at hle
  have happ : ((V : X.Opens).ι).appLE
        ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens))
        (⊤ : (V : X.Opens).toScheme.Opens) e
      = (((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  rw [happ] at hle
  rw [hV]
  refine le_of_map_le_of_left_inverse _
    ((((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv.hom) ?_ hle
  intro x
  have hxx : ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have h2 : (((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv).hom x = x := by
    rw [hxx]; simp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

private theorem pow_mul_mem_of_restrict_mem {X : Scheme.{u}} (V : X.affineOpens)
    (C : Ideal Γ(X, (V : X.Opens))) (f a : Γ(X, (V : X.Opens)))
    (hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom C) :
    ∃ n : ℕ, f ^ n • a ∈ C := by
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f))
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)] at hmem
  obtain ⟨⟨⟨c, hc⟩, ⟨m, hm⟩⟩, heq⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  have heq' : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) (a * m)
      = (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) c := by
    simpa using heq
  obtain ⟨d, hd⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp heq'
  obtain ⟨j, hj⟩ := d.2
  have hj' : f ^ j = (d : Γ(X, (V : X.Opens))) := hj
  refine ⟨j + k, ?_⟩
  have hmul : f ^ (j + k) * a = (d : Γ(X, (V : X.Opens))) * c := by
    rw [pow_add, hj', hk', mul_assoc, mul_comm m a]
    exact hd
  rw [smul_eq_mul, hmul]
  exact Ideal.mul_mem_left _ _ hc

theorem ideal_le_of_open_cover {ι : Type v} (U : ι → B.Opens)
    (hU : ∀ b : ↥B, ∃ i, b ∈ U i) (J K : B.IdealSheafData)
    (h : ∀ i, J.comap (U i).ι ≤ K.comap (U i).ι) : J ≤ K := by
  show ∀ V : B.affineOpens, J.ideal V ≤ K.ideal V
  intro V a ha
  have h_loc_11180 : IsAffineOpen (V : B.Opens) := V.2
  have hlo_136 : Ideal.span {f : Γ(B, (V : B.Opens)) | ∃ i, B.basicOpen f ≤ U i} = ⊤ := by
    refine span_eq_top_of_basic_open_cover_1 h_loc_11180 _ ?_
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨f, h_le_7658, hxf⟩ :=
      AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le h_loc_11180 (⟨x, hi⟩ : ↥(U i)) hx
    exact ⟨f, ⟨i, h_le_7658⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (K.ideal V) _ hlo_136 a ?_
  rintro ⟨f, i, h_le_7658⟩
  have hcomap : J.comap (B.basicOpen f).ι ≤ K.comap (B.basicOpen f).ι :=
    comap_le_of_open_le h_le_7658 (h i)
  have h_loc_13933 : J.ideal (B.affineBasicOpen f) ≤ K.ideal (B.affineBasicOpen f) :=
    ideal_le_of_comap_le (B.affineBasicOpen f) hcomap
  have ha' : (B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom a
      ∈ J.ideal (B.affineBasicOpen f) := by
    rw [← J.map_ideal_basicOpen V f]
    exact Ideal.mem_map_of_mem _ ha
  have ha'' := h_loc_13933 ha'
  rw [← K.map_ideal_basicOpen V f] at ha''
  exact pow_mul_mem_of_restrict_mem V (K.ideal V) f a ha''

private theorem comap_inv_hom {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem le_of_faithfully_flat_comap (γ : A ⟶ B)
    (hγ : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition γ) [AlgebraicGeometry.Surjective γ]
    (J K : B.IdealSheafData) (h : J.comap γ ≤ K.comap γ) : J ≤ K := by
  refine ideal_le_of_open_cover
    (fun p : { U : A.Opens // IsOpenImmersion (U.ι ≫ γ) } => open_image_of_restriction γ p.1 p.2) ?_ J K ?_
  · intro b
    obtain ⟨U, hU, hb⟩ := mem_restricted_open_image γ hγ b
    exact ⟨⟨U, hU⟩, hb⟩
  · rintro ⟨W, hW⟩
    show J.comap (open_image_of_restriction γ W hW).ι ≤ K.comap (open_image_of_restriction γ W hW).ι
    have key : ∀ L : B.IdealSheafData,
        (L.comap (open_image_of_restriction γ W hW).ι).comap (iso_open_image γ W hW).hom
          = (L.comap γ).comap W.ι := by
      intro L
      rw [← Scheme.IdealSheafData.comap_comp, iso_open_image_hom_comp_inclusion,
        ← Scheme.IdealSheafData.comap_comp]
    have h1 : (J.comap (open_image_of_restriction γ W hW).ι).comap (iso_open_image γ W hW).hom
        ≤ (K.comap (open_image_of_restriction γ W hW).ι).comap (iso_open_image γ W hW).hom := by
      rw [key J, key K]
      exact Scheme.IdealSheafData.comap_mono W.ι h
    have h2 : ((J.comap (open_image_of_restriction γ W hW).ι).comap (iso_open_image γ W hW).hom).comap
          (iso_open_image γ W hW).inv
        ≤ ((K.comap (open_image_of_restriction γ W hW).ι).comap (iso_open_image γ W hW).hom).comap
          (iso_open_image γ W hW).inv :=
      Scheme.IdealSheafData.comap_mono (iso_open_image γ W hW).inv h1
    rwa [comap_inv_hom, comap_inv_hom] at h2

private theorem smooth_open_comp {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth (U.ι ≫ g) := by
  have : AlgebraicGeometry.Smooth g := hg
  infer_instance

private theorem smooth_of_iso_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (k : Y ⟶ Z)
    (hk : AlgebraicGeometry.Smooth (e.hom ≫ k)) : AlgebraicGeometry.Smooth k := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ k) := hk
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ k) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2

theorem smooth_of_surjective_comp {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition γ)
    (h : AlgebraicGeometry.Smooth (γ ≫ f)) : AlgebraicGeometry.Smooth f := by
  choose U hU hmem using fun b : ↥B => mem_restricted_open_image γ hγ b
  have htop : (⨆ b : ↥B, open_image_of_restriction γ (U b) (hU b)) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hmem x⟩
  have eval2_smul_of_is_homogeneous : ∀ b : ↥B, AlgebraicGeometry.Smooth ((open_image_of_restriction γ (U b) (hU b)).ι ≫ f) := by
    intro b
    refine smooth_of_iso_comp (iso_open_image γ (U b) (hU b))
      ((open_image_of_restriction γ (U b) (hU b)).ι ≫ f) ?_
    rw [open_image_iso_comp_assoc γ (U b) (hU b) f]
    exact smooth_open_comp (U b) (γ ≫ f) h
  exact IsZariskiLocalAtSource.of_iSup_eq_top _ htop eval2_smul_of_is_homogeneous

private theorem cover_condition_pullback_snd {X Y W : Scheme.{u}} (g : X ⟶ Y)
    (hg : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition g) (t : W ⟶ Y) :
    SchemeConstructions_1.cubic_splitting_scheme_morphism_condition (Limits.pullback.snd g t) := by
  intro x
  obtain ⟨V, hxV, hV⟩ := hg ((Limits.pullback.fst g t).base x)
  have : IsOpenImmersion (V.ι ≫ g) := hV
  refine ⟨(Limits.pullback.fst g t) ⁻¹ᵁ V, hxV, ?_⟩
  have hsq : CategoryTheory.IsPullback
      (Limits.pullback.fst g t ∣_ V)
      (((Limits.pullback.fst g t) ⁻¹ᵁ V).ι ≫ Limits.pullback.snd g t)
      (V.ι ≫ g) t :=
    (AlgebraicGeometry.isPullback_morphismRestrict (Limits.pullback.fst g t) V).paste_vert
      (CategoryTheory.IsPullback.of_hasPullback g t)
  rw [← hsq.isoPullback_hom_snd]
  infer_instance

theorem smooth_descent_cover {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    (Z : B.IdealSheafData)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition γ)
    (h : AlgebraicGeometry.Smooth ((Z.comap γ).subschemeι ≫ γ ≫ f)) :
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
  have h1 : AlgebraicGeometry.Smooth (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) := by
    refine smooth_of_iso_comp (Z.comapIso γ)
      (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) ?_
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst Z γ]
    exact h
  have h2 : AlgebraicGeometry.Smooth
      (Limits.pullback.snd γ Z.subschemeι ≫ Z.subschemeι ≫ f) := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact h1
  exact smooth_of_surjective_comp (Limits.pullback.snd γ Z.subschemeι) (Z.subschemeι ≫ f)
    (cover_condition_pullback_snd γ hγ Z.subschemeι) h2

private theorem descended_chart_comp_structure {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m) :
    ((iso_open_image γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ structure_morphism k m
      = (open_image_of_restriction γ W hW).ι ≫ q := by
  have h1 : (X.homOfLE hWV ≫ c.map) ≫ structure_morphism k m = W.ι ≫ γ ≫ q := by
    calc (X.homOfLE hWV ≫ c.map) ≫ structure_morphism k m
        = X.homOfLE hWV ≫ c.map ≫ structure_morphism k m := Category.assoc _ _ _
      _ = X.homOfLE hWV ≫ V.ι ≫ γ ≫ q := by rw [c.scheme_relation]
      _ = (X.homOfLE hWV ≫ V.ι) ≫ γ ≫ q := (Category.assoc _ _ _).symm
      _ = W.ι ≫ γ ≫ q := by rw [Scheme.homOfLE_ι]
  calc ((iso_open_image γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ structure_morphism k m
      = (iso_open_image γ W hW).inv ≫ (X.homOfLE hWV ≫ c.map) ≫ structure_morphism k m := by
        simp only [Category.assoc]
    _ = (iso_open_image γ W hW).inv ≫ W.ι ≫ γ ≫ q := by rw [h1]
    _ = (open_image_of_restriction γ W hW).ι ≫ q := open_image_iso_inv_comp γ W hW q

private theorem etale_descended_chart {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m) :
    AlgebraicGeometry.Etale ((iso_open_image γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.scheme_compatibility_2
  have : IsOpenImmersion (iso_open_image γ W hW).inv := inferInstance
  infer_instance

private noncomputable def etale_chart_on_open_image {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m) :
    EtaleCoordinateChart q (open_image_of_restriction γ W hW) m where
  map := (iso_open_image γ W hW).inv ≫ X.homOfLE hWV ≫ c.map
  scheme_relation := descended_chart_comp_structure q γ hWV hW c
  scheme_compatibility_2 := etale_descended_chart q γ hWV hW c

private theorem restricted_chart_stratum {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m)
    (T : Finset (Fin m)) :
    (etale_chart_on_open_image q γ hWV hW c).coordinate_stratum_ideal_1 T
      = ((c.coordinate_stratum_ideal_1 T).comap (X.homOfLE hWV)).comap (iso_open_image γ W hW).inv := by
  have e1 : ((c.coordinate_stratum_ideal_1 T).comap (X.homOfLE hWV)).comap (iso_open_image γ W hW).inv
      = (c.coordinate_stratum_ideal_1 T).comap ((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : (c.coordinate_stratum_ideal_1 T).comap ((iso_open_image γ W hW).inv ≫ X.homOfLE hWV)
      = (coordinate_ideal_sheaf k m T).comap
          (((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map) := by
    rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
  have spe_100 : (coordinate_ideal_sheaf k m T).comap
        (((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map)
      = (etale_chart_on_open_image q γ hWV hW c).coordinate_stratum_ideal_1 T :=
    congrArg (fun g => (coordinate_ideal_sheaf k m T).comap g)
      (Category.assoc (iso_open_image γ W hW).inv (X.homOfLE hWV) c.map)
  exact ((e1.trans e2).trans spe_100).symm

private theorem restrict_comap_open_image {X Y : Scheme.{u}} (γ : X ⟶ Y) {V W : X.Opens}
    (hWV : W ≤ V) (hW : IsOpenImmersion (W.ι ≫ γ)) (J : Y.IdealSheafData) :
    restrict_ideal_sheaf J (open_image_of_restriction γ W hW)
      = ((restrict_ideal_sheaf (J.comap γ) V).comap (X.homOfLE hWV)).comap
          (iso_open_image γ W hW).inv := by
  have hcomp : (((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
      = (open_image_of_restriction γ W hW).ι := by
    calc (((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
        = (iso_open_image γ W hW).inv ≫ (X.homOfLE hWV ≫ V.ι) ≫ γ := by
          simp only [Category.assoc]
      _ = (iso_open_image γ W hW).inv ≫ W.ι ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = (open_image_of_restriction γ W hW).ι := open_image_iso_inv_comp_1 γ W hW
  have e1 : (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (iso_open_image γ W hW).inv
      = ((J.comap γ).comap V.ι).comap ((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : ((J.comap γ).comap V.ι).comap ((iso_open_image γ W hW).inv ≫ X.homOfLE hWV)
      = (J.comap γ).comap (((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have spe_100 : (J.comap γ).comap (((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι)
      = J.comap ((((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have finite_prime_condition_of_max_valuation_diff : J.comap ((((iso_open_image γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ)
      = J.comap (open_image_of_restriction γ W hW).ι := by rw [hcomp]
  show J.comap (open_image_of_restriction γ W hW).ι
      = (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (iso_open_image γ W hW).inv
  exact ((e1.trans e2).trans (spe_100.trans finite_prime_condition_of_max_valuation_diff)).symm

theorem boundary_resolution_descent {k : Type u} [Field k] (p : B ⟶ Spec (CommRingCat.of k))
    (γ : A ⟶ B) [AlgebraicGeometry.Surjective γ]
    (hγ : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition γ)
    (Z : B.IdealSheafData) (L : List B.IdealSheafData)
    (h : boundary_resolution_condition (γ ≫ p) (Z.comap γ) (L.map (fun D => D.comap γ))) :
    boundary_resolution_condition p Z L := by
  intro x hx
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) x
  have h_mem_970 : a ∈ (Z.comap γ).support := by
    rw [← one_le_ideal_order_iff_mem_support]
    refine le_trans ?_ (order_le_comap_order γ Z a)
    rw [ha]
    exact (one_le_ideal_order_iff_mem_support Z x).mpr hx
  obtain ⟨V, h_subset_92, m, c, prepend_two_weights, S, hinj, hnone, hsome, h_loc_6571⟩ := h a h_mem_970
  obtain ⟨threshold_subspace_1, h_arg_8642, h_loc_10578⟩ := hγ a
  have h_loc_20401 : IsOpenImmersion (threshold_subspace_1.ι ≫ γ) := h_loc_10578
  have hWV : V ⊓ threshold_subspace_1 ≤ V := inf_le_left
  have hWU : V ⊓ threshold_subspace_1 ≤ threshold_subspace_1 := inf_le_right
  have h_loc_11090 : a ∈ V ⊓ threshold_subspace_1 := ⟨h_subset_92, h_arg_8642⟩
  have h_loc_15977 : (V ⊓ threshold_subspace_1).ι ≫ γ = A.homOfLE hWU ≫ threshold_subspace_1.ι ≫ γ := by
    calc (V ⊓ threshold_subspace_1).ι ≫ γ = (A.homOfLE hWU ≫ threshold_subspace_1.ι) ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = A.homOfLE hWU ≫ threshold_subspace_1.ι ≫ γ := Category.assoc _ _ _
  have hW : IsOpenImmersion ((V ⊓ threshold_subspace_1).ι ≫ γ) := by
    rw [h_loc_15977]
    infer_instance
  have hmem : a ∈ Set.range ⇑(V ⊓ threshold_subspace_1).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact h_loc_11090
  obtain ⟨w, hw⟩ := hmem
  have hxP : x ∈ open_image_of_restriction γ (V ⊓ threshold_subspace_1) hW := by
    refine (mem_open_image_iff γ (V ⊓ threshold_subspace_1) hW x).mpr ⟨w, ?_⟩
    have hc : ((V ⊓ threshold_subspace_1).ι ≫ γ).base w = γ.base ((V ⊓ threshold_subspace_1).ι.base w) := by simp
    rw [hc, hw, ha]
  have hlen : (L.map (fun D => D.comap γ)).length = L.length := by simp
  refine ⟨open_image_of_restriction γ (V ⊓ threshold_subspace_1) hW, hxP, m, etale_chart_on_open_image p γ hWV hW c, prepend_two_weights, S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    exact hinj i (by rw [hlen]; exact hi) j (by rw [hlen]; exact hj) t hti integral_polynomial_relation_holds
  · intro i hi hni
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hnone i hi' hni
    rw [h2] at h1
    rw [restrict_comap_open_image γ hWV hW (L[i]'hi), h1, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_top]
  · intro i hi t hti
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hsome i hi' t hti
    rw [h2] at h1
    rw [restrict_comap_open_image γ hWV hW (L[i]'hi), h1, restricted_chart_stratum]
  · rw [restrict_comap_open_image γ hWV hW Z, h_loc_6571, restricted_chart_stratum]

private theorem smooth_tower_stages {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : IdealSheafTowerWithProjections p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.proj_succ j, Category.assoc]
      rw [he]
      exact smooth_comp_of_center_condition (t.boundary_open_subscheme_property j hj) (t.boundary_lt_eq j hj)

private theorem pullback_ideal_tower_compatibility {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemeTowerOver X}
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.tower_component_map D i hi ≫ d.proj i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [SchemeTowerOver.proj_zero_1, t.proj_zero]
      exact t.tower_component_zero D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.tower_component_map D (j + 1) hi ≫ d.map j = t.map j ≫ t.tower_component_map D j (le_of_lt hj) :=
        t.tower_component_succ D j hj
      have h2 : t.tower_component_map D j (le_of_lt hj) ≫ d.proj j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.tower_component_map D (j + 1) hi ≫ d.proj (j + 1)
          = t.tower_component_map D (j + 1) hi ≫ d.map j ≫ d.proj j := by rw [SchemeTowerOver.proj_succ]
        _ = (t.tower_component_map D (j + 1) hi ≫ d.map j) ≫ d.proj j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.tower_component_map D j (le_of_lt hj)) ≫ d.proj j := by rw [h1]
        _ = t.map j ≫ t.tower_component_map D j (le_of_lt hj) ≫ d.proj j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.proj_succ j]

private theorem smooth_surjective_descent {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemeTowerOver X}
    (t : IdealSheafTowerWithProjections (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemeConstructions_1.cubic_splitting_scheme_morphism_condition (D.comp i (t.le_boundary_tower_length hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.ideal_transform_tower I m i).comap (t.tower_component_map D i (le_of_lt hi))) :
    d.ideal_transform_tower I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := smooth_tower_stages t i (le_of_lt hi)
  have height_linear_forms_le : t.ideal i ≤ t.center i ^ m :=
    ideal_boundary_of_smooth_center (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.boundary_open_subscheme_property i hi) m (t.invariant_boundary_lt_eq i hi)
  have : AlgebraicGeometry.Surjective (t.tower_component_map D i (le_of_lt hi)) :=
    t.surjective_stage_of_tower D i (le_of_lt hi)
  have hc : (d.center i).comap (t.tower_component_map D i (le_of_lt hi)) = t.center i :=
    (t.cartesian_center_eq_comap D i hi).symm
  refine le_of_faithfully_flat_comap (t.tower_component_map D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.ideal_transform_tower I m i).comap (t.tower_component_map D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := height_linear_forms_le
    _ = ((d.center i).comap (t.tower_component_map D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.tower_component_map D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.comap_pow (d.center i) (t.tower_component_map D i (le_of_lt hi)) m).symm

private theorem smooth_cover_ideal_descent {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemeTowerOver X}
    (t : IdealSheafTowerWithProjections (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (h_loc_1758 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemeConstructions_1.cubic_splitting_scheme_morphism_condition (D.comp i (t.le_boundary_tower_length hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.ideal_transform_tower I m i).comap (t.tower_component_map D i hi) := by
  have hlen : t.length = d.length := t.cartesian_tower_length_eq D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.tower_component_map D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.tower_component_zero D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.eq_zero_of_pderiv_closed
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.tower_component_map D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.tower_component_map D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.ideal_transform_tower I m 0).comap (t.tower_component_map D 0 hi) := by rw [SchemeTowerOver.ideal_transform_tower_zero]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_le_2117 : t.ideal j = (d.ideal_transform_tower I m j).comap (t.tower_component_map D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.ideal_transform_tower I m j ≤ d.center j ^ m :=
        smooth_surjective_descent t D hcomp j hj h_le_2117
      have h_loc_2026 : j < d.length := by rw [← hlen]; exact hj
      have h_le_7530 : j + 1 ≤ d.length := h_loc_2026
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_loc_1758 (j + 1) h_le_7530
      obtain ⟨B, hB, -⟩ := exists_unique_ideal_transform (d.map j) (d.center j)
        (d.ideal_transform_tower I m j) m (d.boundary_lt_eq j h_loc_2026) hle
      have h_loc_1045 : pullback_ideal_sheaf (d.map j) (d.center j) ^ m * d.ideal_transform_tower I m (j + 1)
          = (d.ideal_transform_tower I m j).comap (d.map j) := d.ideal_transform_comparison I m j ⟨B, hB⟩
      have commute_adjoin_of_commute_pow : t.tower_component_map D (j + 1) hi ≫ d.map j = t.map j ≫ t.tower_component_map D j (le_of_lt hj) :=
        t.tower_component_succ D j hj
      have h_loc_16384 : pullback_ideal_sheaf (t.map j) (t.center j)
          = (pullback_ideal_sheaf (d.map j) (d.center j)).comap (t.tower_component_map D (j + 1) hi) :=
        t.pullback_center_eq D j hj
      have key : pullback_ideal_sheaf (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = pullback_ideal_sheaf (t.map j) (t.center j) ^ m *
              (d.ideal_transform_tower I m (j + 1)).comap (t.tower_component_map D (j + 1) hi) := by
        calc pullback_ideal_sheaf (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.boundary_index_lt_1 j hj
          _ = ((d.ideal_transform_tower I m j).comap (t.tower_component_map D j (le_of_lt hj))).comap (t.map j) := by
              rw [h_le_2117]
          _ = (d.ideal_transform_tower I m j).comap (t.map j ≫ t.tower_component_map D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.ideal_transform_tower I m j).comap (t.tower_component_map D (j + 1) hi ≫ d.map j) := by rw [commute_adjoin_of_commute_pow]
          _ = ((d.ideal_transform_tower I m j).comap (d.map j)).comap (t.tower_component_map D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (pullback_ideal_sheaf (d.map j) (d.center j) ^ m *
                d.ideal_transform_tower I m (j + 1)).comap (t.tower_component_map D (j + 1) hi) := by rw [h_loc_1045]
          _ = (pullback_ideal_sheaf (d.map j) (d.center j) ^ m).comap (t.tower_component_map D (j + 1) hi) *
                (d.ideal_transform_tower I m (j + 1)).comap (t.tower_component_map D (j + 1) hi) :=
              Scheme.IdealSheafData.ideal_sheaf_comap_mul _ _ _
          _ = ((pullback_ideal_sheaf (d.map j) (d.center j)).comap (t.tower_component_map D (j + 1) hi)) ^ m *
                (d.ideal_transform_tower I m (j + 1)).comap (t.tower_component_map D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_pow]
          _ = pullback_ideal_sheaf (t.map j) (t.center j) ^ m *
                (d.ideal_transform_tower I m (j + 1)).comap (t.tower_component_map D (j + 1) hi) := by rw [h_loc_16384]
      exact cancel_ideal_power_left
        (pullback_ideal_sheaf_condition (t.boundary_lt_eq j hj)) m key

private theorem smooth_cover_boundary_descent {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : SchemeTowerOver X)
    (t : IdealSheafTowerWithProjections (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (h_loc_1758 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_loc_18819 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemeConstructions_1.cubic_splitting_scheme_morphism_condition (D.comp i (t.le_boundary_tower_length hi))) :
    d.SchemeTowerIdealConditions p I m E := by
  have hlen : t.length = d.length := t.cartesian_tower_length_eq D
  have h_loc_4019 : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.ideal_transform_tower I m i).comap (t.tower_component_map D i hi) :=
    smooth_cover_ideal_descent t D h_loc_1758 hcomp
  have hle : ∀ i : ℕ, i < t.length → d.ideal_transform_tower I m i ≤ d.center i ^ m := by
    intro i hi
    exact smooth_surjective_descent t D hcomp i hi (h_loc_4019 i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i local_valuation_transfer_of_variable_family
    have hi : i < t.length := by rw [hlen]; exact local_valuation_transfer_of_variable_family
    have h_loc_16513 : i + 1 ≤ d.length := local_valuation_transfer_of_variable_family
    have : IsLocallyNoetherian (d.obj (i + 1)) := h_loc_1758 (i + 1) h_loc_16513
    obtain ⟨B, hB, -⟩ := exists_unique_ideal_transform (d.map i) (d.center i)
      (d.ideal_transform_tower I m i) m (d.boundary_lt_eq i local_valuation_transfer_of_variable_family) (hle i hi)
    exact ⟨B, hB⟩
  · intro i local_valuation_transfer_of_variable_family
    have hi : i < t.length := by rw [hlen]; exact local_valuation_transfer_of_variable_family
    exact support_subset_order_locus_of_le_pow (d.center i) (d.ideal_transform_tower I m i) m (hle i hi)
  · intro i local_valuation_transfer_of_variable_family
    have hi : i < t.length := by rw [hlen]; exact local_valuation_transfer_of_variable_family
    have : AlgebraicGeometry.Surjective (t.tower_component_map D i (le_of_lt hi)) :=
      t.surjective_stage_of_tower D i (le_of_lt hi)
    refine smooth_descent_cover (t.tower_component_map D i (le_of_lt hi)) (d.proj i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.tower_component_map D i (le_of_lt hi)) = t.center i :=
      (t.cartesian_center_eq_comap D i hi).symm
    have hpr : t.tower_component_map D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, pullback_ideal_tower_compatibility t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.smooth_boundary_strata i hi
  · intro i local_valuation_transfer_of_variable_family
    have hi : i < t.length := by rw [hlen]; exact local_valuation_transfer_of_variable_family
    have : AlgebraicGeometry.Surjective (t.tower_component_map D i (le_of_lt hi)) :=
      t.surjective_stage_of_tower D i (le_of_lt hi)
    refine boundary_resolution_descent (d.proj i ≫ p) (t.tower_component_map D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.transform_ideal_list_2 E i) ?_
    have hc : (d.center i).comap (t.tower_component_map D i (le_of_lt hi)) = t.center i :=
      (t.cartesian_center_eq_comap D i hi).symm
    have hb : (d.transform_ideal_list_2 E i).map (fun A => A.comap (t.tower_component_map D i (le_of_lt hi))) = t.boundary i :=
      (t.flat_tower_transform_compatibility D h_loc_1758 h_loc_18819 i (le_of_lt hi)).symm
    have hpr : t.tower_component_map D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, pullback_ideal_tower_compatibility t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.boundary_open_subscheme_property i hi

theorem smooth_normalized_scheme (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (h_arg_14715 : ℕ → scheme_parameter_type.{u}) (T : SchemeOverField.{u})
    (h : SchemeConstructions_1.CubicSplittingHeightData P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    [AlgebraicGeometry.Smooth (SchemeAlgebra.normalized_scheme_projection T h.valid)]
    [AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (h_arg_9173 : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition (SchemeAlgebra.normalized_scheme_projection T h.valid))
    (h_arg_166 : 1 ≤ SchemeAlgebra.boundary_length_1 T)
    (d : SchemeTowerOver T.scheme)
    (hpb : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
      (SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid).toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers)
    (h_loc_1758 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_loc_18819 : ∀ i ≤ (SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid).length,
      IsLocallyNoetherian ((SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid).obj i))
    (hcomp : ∀ D : CartesianSchemeTowerMap (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid).boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers,
      ∀ (i : ℕ) (hi : i ≤ (SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid).length),
        SchemeConstructions_1.cubic_splitting_scheme_morphism_condition
          (D.comp i ((SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid).le_boundary_tower_length hi))) :
    d.SchemeTowerIdealConditions T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T h.valid)
      (SchemeAlgebra.boundary_length_1 T) T.boundary := by
  have : AlgebraicGeometry.Flat (SchemeAlgebra.normalized_scheme_projection T h.valid) := inferInstance
  have D : CartesianSchemeTowerMap (SchemeAlgebra.normalized_scheme_projection T h.valid)
      (SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid).boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers :=
    hpb.tower_map_condition
  exact smooth_cover_boundary_descent T.structure_morphism_to_spec (SchemeAlgebra.normalized_scheme_projection T h.valid)
    (SchemeAlgebra.gap_basis_ideal T h.valid) (SchemeAlgebra.boundary_length_1 T) T.boundary d
    (SchemeConstructions_1.transform_tower hinv h_arg_14715 T h.valid) D h_loc_1758 h_loc_18819 (hcomp D)

end SchemeGeometry_7
