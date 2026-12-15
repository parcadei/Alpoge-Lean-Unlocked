import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.CoordinateHyperplaneIdeal_M00076
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.OrderCoordinateStratumLeOne_M00989
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.MemSupportComapOfMemSupport_M17658
import R.IdealSheafLocusRules_M27196
import R.ClosedIdealEqVanishingIdeal_M54429

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7.dual_number_valuation_condition

private theorem ideal_sheaf_le_of_affine {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : ∀ V : X.affineOpens, I.ideal V ≤ J.ideal V) : I ≤ J := h

private theorem ring_iso_hom_injective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Injective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.injective

private theorem ring_iso_surjective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.surjective

private theorem ker_iso_le {A B : CommRingCat.{u}} (e : A ≅ B) (I : Ideal A) :
    RingHom.ker e.hom.hom ≤ I := by
  intro x hx
  have hx0 : e.hom.hom x = e.hom.hom 0 := by
    simpa [RingHom.mem_ker] using hx
  have hz : x = 0 := ring_iso_hom_injective e hx0
  simp [hz]

private theorem is_reduced_quotient_of_radical {R : Type u} [CommRing R] (I : Ideal R)
    (h : I.radical = I) : _root_.IsReduced (R ⧸ I) :=
  (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_eq_iff.mp h)

private theorem is_reduced_localization {R S : Type u} [CommRing R] [CommRing S]
    (alg : Algebra R S) (M : Submonoid R) (hloc : @IsLocalization R _ M S _ alg)
    (h_loc_10644 : _root_.IsReduced R) : _root_.IsReduced S :=
  @isReduced_localizationPreserves R _ M S _ alg hloc h_loc_10644

private theorem radical_vanishing_ideal_1 {R : Type u} [CommRing R]
    (t : Set (PrimeSpectrum R)) :
    (PrimeSpectrum.vanishingIdeal t).radical = PrimeSpectrum.vanishingIdeal t :=
  (PrimeSpectrum.isRadical_vanishingIdeal t).radical

private theorem is_reduced_subscheme_of_radical {X : Scheme.{u}} (J : X.IdealSheafData)
    (blo_104 : ∀ U : X.affineOpens, (J.ideal U).radical = J.ideal U) :
    AlgebraicGeometry.IsReduced J.subscheme := by
  have hst : ∀ y : ↥(J.subscheme), _root_.IsReduced ↑((J.subscheme).presheaf.stalk y) := by
    intro y
    obtain ⟨U, hyU, hU⟩ :=
      AlgebraicGeometry.Scheme.exists_affine_open_neighborhood_1 (J.subschemeι.base y)
    have hV : IsAffineOpen (J.subschemeι ⁻¹ᵁ U) := hU.preimage J.subschemeι
    have hy : y ∈ J.subschemeι ⁻¹ᵁ U := hyU
    have h_loc_1305 : _root_.IsReduced (↑Γ(X, U) ⧸ J.ideal ⟨U, hU⟩) :=
      is_reduced_quotient_of_radical _ (blo_104 ⟨U, hU⟩)
    have h_loc_2874 : _root_.IsReduced ↑Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) := by
      refine ⟨fun z hz => ?_⟩
      obtain ⟨n, hn⟩ := hz
      apply ring_iso_hom_injective (J.subschemeObjIso ⟨U, hU⟩)
      rw [map_zero]
      refine h_loc_1305.eq_zero _ ⟨n, ?_⟩
      rw [← map_pow, hn, map_zero]
    show _root_.IsReduced
      ↑((J.subscheme).presheaf.stalk ((⟨y, hy⟩ : ↥(J.subschemeι ⁻¹ᵁ U)) : ↥(J.subscheme)))
    exact is_reduced_localization _ (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (hV.isLocalization_stalk ⟨y, hy⟩) h_loc_2874
  have := hst
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk _

private theorem is_reduced_vanishing_subscheme {X : Scheme.{u}} (Z : Closeds ↥X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  refine is_reduced_subscheme_of_radical _ (fun U => ?_)
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact radical_vanishing_ideal_1 _

private theorem support_vanishing_ideal_2 {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem radical_vanishing_ideal {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).radical
      = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact Scheme.IdealSheafData.gc.u_l_u_eq_u Z

private theorem le_vanishing_ideal_of_subset {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have h' : Z ≤ I.support := h
  exact (Scheme.IdealSheafData.gc I Z).mp h'

private theorem radical_comap_open_immersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (hI : I.radical = I) :
    (I.comap f).radical = I.comap f := by
  refine le_antisymm (ideal_sheaf_le_of_affine ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have hV : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) := fun x hx => ⟨x, hx, rfl⟩
  have is_unit_of_matrix_base_change := Scheme.IdealSheafData.comap_ideal_affine I f
    ⟨f ''ᵁ (V : X.Opens), hV⟩ V e
  have hiso : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e
      = (f.appIso (V : X.Opens)).hom := (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  have hsurj : Function.Surjective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
    rw [hiso]; exact ring_iso_surjective _
  have exists_det_difference_representation : RingHom.ker (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom
      ≤ I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [hiso]; exact ker_iso_le _ _
  have h_loc_5794 : (I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩).radical
      = I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [← Scheme.IdealSheafData.radical_ideal, hI]
  have hrw : ((I.comap f).ideal V).radical = (I.comap f).ideal V := by
    rw [is_unit_of_matrix_base_change, ← Ideal.map_radical_of_surjective hsurj exists_det_difference_representation, h_loc_5794]
  exact le_of_eq ((Scheme.IdealSheafData.radical_ideal (I.comap f) V).trans hrw)

private theorem radical_ker_of_reduced {A B : Scheme.{u}} (g : A ⟶ B)
    [AlgebraicGeometry.IsAffineHom g] [AlgebraicGeometry.IsReduced A] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm (ideal_sheaf_le_of_affine ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have key : ∀ y : Γ(B, (V : B.Opens)), y ∈ (Scheme.Hom.ker g).ideal V ↔
      (Scheme.Hom.app g (V : B.Opens)).hom y = 0 := by
    intro y
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    simp [Scheme.IdealSheafData.ideal_bot, Ideal.mem_comap, Pi.bot_apply, Submodule.mem_bot]
  rw [Scheme.IdealSheafData.radical_ideal]
  intro y hy
  obtain ⟨n, hn⟩ := hy
  refine (key y).2 ?_
  have : _root_.IsReduced Γ(A, g ⁻¹ᵁ (V : B.Opens)) := inferInstance
  refine IsNilpotent.eq_zero ⟨n, ?_⟩
  rw [← map_pow]
  exact (key _).1 hn

private theorem is_iso_pullback_snd_of_le {X : Scheme.{u}} (H J : X.IdealSheafData)
    (h : H ≤ J) : IsIso (Limits.pullback.snd H.subschemeι J.subschemeι) := by
  have exists_det_difference_representation : Scheme.Hom.ker H.subschemeι ≤ Scheme.Hom.ker J.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact h
  have h_loc_10031 : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι exists_det_difference_representation
      ≫ H.subschemeι = J.subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ exists_det_difference_representation
  have h_exists_120 : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι exists_det_difference_representation
      ≫ H.subschemeι = 𝟙 J.subscheme ≫ J.subschemeι := by
    rw [h_loc_10031, Category.id_comp]
  refine ⟨Limits.pullback.lift _ _ h_exists_120, ?_, Limits.pullback.lift_snd _ _ h_exists_120⟩
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
    have hmono : Mono H.subschemeι := inferInstance
    apply hmono.right_cancellation
    rw [Category.assoc, h_loc_10031, Limits.pullback.condition]
  · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id, Category.id_comp]

private theorem vanishing_ideal_subscheme_preimage {X : Scheme.{u}} (H : X.IdealSheafData)
    (Z : Closeds ↥X) (h_arg_3038 : (Z : Set ↥X) ⊆ (H.support : Set ↥X))
    (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = H.subschemeι.base ⁻¹' (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have h_loc_10644 : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := is_reduced_vanishing_subscheme Z
  have h_le_8722 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z :=
    le_vanishing_ideal_of_subset H Z h_arg_3038
  have : IsIso (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    is_iso_pullback_snd_of_le H _ h_le_8722
  have : AlgebraicGeometry.IsOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) := inferInstance
  have : AlgebraicGeometry.IsReduced (Limits.pullback H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have h_loc_1568 : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι :=
    radical_ker_of_reduced (Limits.pullback.fst H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑H.subschemeι ⁻¹'
      ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set ↥X) = (S : Set ↥(H.subscheme))
    rw [support_vanishing_ideal_2, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical := h_loc_1568.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

private theorem support_vanishing_ideal_restriction {W : Scheme.{u}} (U : W.Opens) (T : Closeds ↥W) :
    ((((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) : Set ↥(U.toScheme))
      = U.ι.base ⁻¹' (T : Set ↥W) := by
  rw [Scheme.IdealSheafData.support_comap]
  show ⇑U.ι ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥W)
    = ⇑U.ι ⁻¹' (T : Set ↥W)
  rw [support_vanishing_ideal_2]

private theorem vanishing_ideal_restrict_support {W : Scheme.{u}} (U : W.Opens)
    (T : Closeds ↥W) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
      = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  exact (radical_comap_open_immersion U.ι _ (radical_vanishing_ideal T)).symm

private theorem le_comap_vanishing_ideal {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W)
    (h_loc_14443 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    H ≤ (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι := by
  rw [vanishing_ideal_restrict_support U T]
  refine le_vanishing_ideal_of_subset H _ ?_
  rw [support_vanishing_ideal_restriction]
  exact h_loc_14443

private theorem local_subscheme_support_comparison {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (h_loc_14443 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  rw [vanishing_ideal_restrict_support U T]
  refine vanishing_ideal_subscheme_preimage H _ ?_ S ?_
  · rw [support_vanishing_ideal_restriction]
    exact h_loc_14443
  · rw [hS, support_vanishing_ideal_restriction, ← Set.preimage_comp]
    rfl

private theorem exists_subscheme_comap_iso_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ∃ α : (I.comap f).subscheme ⟶ Limits.pullback f I.subschemeι,
      IsIso α ∧ α ≫ Limits.pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
  ⟨(I.comapIso f).hom, inferInstance, Scheme.IdealSheafData.comapIso_hom_fst I f⟩

private theorem smooth_subscheme_of_pullback_snd {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (g : Y ⟶ S)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (I.subschemeι ≫ g))
    (hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  obtain ⟨α, hα, h_arg_3149⟩ := exists_subscheme_comap_iso_pullback f I
  have key : (I.comap f).subschemeι ≫ f ≫ g
      = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by
    calc (I.comap f).subschemeι ≫ f ≫ g
        = (α ≫ Limits.pullback.fst f I.subschemeι) ≫ f ≫ g := by rw [h_arg_3149]
      _ = α ≫ ((Limits.pullback.fst f I.subschemeι ≫ f) ≫ g) := by simp
      _ = α ≫ ((Limits.pullback.snd f I.subschemeι ≫ I.subschemeι) ≫ g) := by
            rw [Limits.pullback.condition]
      _ = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by simp
  rw [key]
  have := hα
  have := eval2_smul_of_is_homogeneous
  have := hsnd
  infer_instance

private theorem exists_irreducible_component (α : Type u) [TopologicalSpace α] (x : α) :
    ∃ C ∈ irreducibleComponents α, x ∈ C :=
  ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
    mem_irreducibleComponent⟩

theorem comap_vanishing_ideal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (T : Closeds ↥Y) (S : Closeds ↥X)
    (hS : (S : Set ↥X) = f.base ⁻¹' (T : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap f =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have h_loc_1568 := radical_comap_open_immersion f
    (Scheme.IdealSheafData.vanishingIdeal T) (radical_vanishing_ideal T)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal T).comap f).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑f ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥Y) = (S : Set ↥X)
    rw [support_vanishing_ideal_2, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal T).comap f
      = ((Scheme.IdealSheafData.vanishingIdeal T).comap f).radical := h_loc_1568.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap f).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

theorem comap_subscheme_inclusion_1 (X : Scheme.{u}) (I : X.IdealSheafData) :
    I.comap I.subschemeι = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h := Scheme.IdealSheafData.comap_map_le (⊥ : (I.subscheme).IdealSheafData) I.subschemeι
  rwa [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] at h

theorem vanishing_ideal_condition : ideal_restriction_principle.{u} := by
  intro W N U H T S x hS h_loc_14443 hN
  simp only [closed_ideal_eq_vanishing_ideal] at hN ⊢
  obtain ⟨V, hxV, h_loc_21031⟩ := (ideal_relation_iff_local_eq _ _ _).1 hN
  have hrange : Set.range ⇑(((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι)
      ⊆ Set.range ⇑V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    have hy : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι y
        ∈ (((H.subschemeι ≫ U.ι) ⁻¹ᵁ V : (H.subscheme).Opens) : Set ↥(H.subscheme)) := by
      rw [← Scheme.Opens.range_ι ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V)]
      exact ⟨y, rfl⟩
    exact hy
  obtain ⟨g, hg⟩ : ∃ g : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).toScheme ⟶ V.toScheme,
      g ≫ V.ι = ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.lift V.ι _ hrange,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hrange⟩
  refine (ideal_relation_iff_local_eq _ _ _).2 ⟨(H.subschemeι ≫ U.ι) ⁻¹ᵁ V, hxV, ?_⟩
  have e : ∀ I : W.IdealSheafData,
      ((I.comap U.ι).comap H.subschemeι).comap ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι
        = (I.comap V.ι).comap g := by
    intro I
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      ← hg, ← Scheme.IdealSheafData.comap_comp]
  rw [e N, h_loc_21031, ← e, local_subscheme_support_comparison U H T S hS h_loc_14443]

theorem smooth_subscheme_congr {X S : Scheme.{u}} (f : X ⟶ S) {K K' : X.IdealSheafData}
    (h : K = K') (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (K'.subschemeι ≫ f)) :
    AlgebraicGeometry.Smooth (K.subschemeι ≫ f) := by
  subst h
  exact eval2_smul_of_is_homogeneous

theorem smooth_comap_subscheme {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (g : Y ⟶ S)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (I.subschemeι ≫ g)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  have : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι) := inferInstance
  exact smooth_subscheme_of_pullback_snd f I g eval2_smul_of_is_homogeneous inferInstance

theorem vanishing_ideal_open_subscheme {k : Type u} [Field k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (_hH : SchemeGeometry_7.ideal_sheaf_over_field_condition (U.ι ≫ p) H)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (h_loc_14443 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hT : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ H.subschemeι ≫ U.ι ≫ p) := by
  have integral_finset := local_subscheme_support_comparison U H T S hS h_loc_14443
  refine smooth_subscheme_congr (H.subschemeι ≫ U.ι ≫ p) integral_finset.symm ?_
  have blo_104 : AlgebraicGeometry.Smooth
      (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι ≫ U.ι ≫ p) :=
    smooth_comap_subscheme U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT
  have : IsIso (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) :=
    is_iso_pullback_snd_of_le H _ (le_comap_vanishing_ideal U H T h_loc_14443)
  have hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) := inferInstance
  exact smooth_subscheme_of_pullback_snd H.subschemeι
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) (U.ι ≫ p) blo_104 hsnd

theorem smooth_irreducible_locus {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (T : Closeds ↥W)
    (h_arg_9114 : IsIrreducible (T : Set ↥W))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p))
    (hcomp : ∀ C ∈ irreducibleComponents ↥W, ¬ C ⊆ (T : Set ↥W))
    (x : ↥W) (hx : x ∈ (T : Set ↥W)) :
    SchemeGeometry_7.ideal_order_at (Scheme.IdealSheafData.vanishingIdeal T) x = 1 := by
  have hp' : AlgebraicGeometry.Smooth p := hp
  have h_loc_12147 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p) := eval2_smul_of_is_homogeneous
  have h_le_7113 : (Scheme.IdealSheafData.vanishingIdeal T).support = T :=
    support_vanishing_ideal_2 T
  have h_loc_21712 : x ∈ (Scheme.IdealSheafData.vanishingIdeal T).support := by
    rw [h_le_7113]; exact hx
  obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
    SchemeGeometry_7.exists_chart_of_smooth_subscheme p
      (Scheme.IdealSheafData.vanishingIdeal T) x h_loc_21712
  rcases S.eq_empty_or_nonempty with h_loc_16074 | ⟨j, hj⟩
  · exfalso
    have key : ∀ y : ↥(U.toScheme),
        SchemeGeometry_7.ideal_order_at (Scheme.IdealSheafData.vanishingIdeal T) (U.ι.base y) = ⊤ := by
      intro y
      have h1 : SchemeGeometry_7.restrict_ideal_sheaf (Scheme.IdealSheafData.vanishingIdeal T) U
          = c.coordinate_stratum_ideal_1 (∅ : Finset (Fin m)) := by rw [hD, h_loc_16074]
      have h2 : (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
          = (⊥ : (SchemeGeometry_7.coordinate_space k m).IdealSheafData).comap c.map := by
        rw [← SchemeGeometry_7.restrict_ideal_sheaf_eq_comap_1, h1, SchemeGeometry_7.EtaleCoordinateChart.coordinate_ideal_eq_comap,
          SchemeGeometry_7.coordinate_ideal_sheaf_empty]
      have h3 : SchemeGeometry_7.ideal_sheaf_stalk ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y
          = SchemeGeometry_7.ideal_sheaf_stalk (⊥ : (U.toScheme).IdealSheafData) y := by
        rw [h2, SchemeGeometry_7.stalk_comap_eq_map, SchemeGeometry_7.ideal_sheaf_stalk_bot, Ideal.map_bot,
          SchemeGeometry_7.ideal_sheaf_stalk_bot]
      have h4 : SchemeGeometry_7.ideal_order_at ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y = ⊤ := by
        rw [SchemeGeometry_7.order_eq_of_stalk_eq h3, SchemeGeometry_7.order_bot_eq_top]
      exact (SchemeGeometry_7.ideal_order_open_immersion U.ι
        (Scheme.IdealSheafData.vanishingIdeal T) y).symm.trans h4
    have hUT : (U : Set ↥W) ⊆ (T : Set ↥W) := by
      intro z hz
      have hrange : Set.range U.ι.base = (U : Set ↥W) := by simp
      obtain ⟨y, rfl⟩ : z ∈ Set.range U.ι.base := by rw [hrange]; exact hz
      have abv_100 : (1 : ℕ∞) ≤ SchemeGeometry_7.ideal_order_at (Scheme.IdealSheafData.vanishingIdeal T)
          (U.ι.base y) := by
        rw [key y]; exact le_top
      have h7 := (SchemeGeometry_7.one_le_ideal_order_iff_mem_support _ _).1 abv_100
      rw [h_le_7113] at h7
      exact h7
    obtain ⟨C, hC, hxC⟩ := exists_irreducible_component (↥W) x
    refine hcomp C hC ?_
    intro z hzC
    by_contra h_loc_16434
    obtain ⟨w, h_loc_23529, h_mem_1579, h_mem_1890⟩ := hC.1.2 (U : Set ↥W) ((T : Set ↥W)ᶜ) U.isOpen
      T.2.isOpen_compl ⟨x, hxC, hxU⟩ ⟨z, hzC, h_loc_16434⟩
    exact h_mem_1890 (hUT h_mem_1579)
  · exact SchemeGeometry_7.stratum_order_on_support p hU c S j hj
      (Scheme.IdealSheafData.vanishingIdeal T) hD x hxU h_loc_21712

end SchemeGeometry_7.dual_number_valuation_condition

end
