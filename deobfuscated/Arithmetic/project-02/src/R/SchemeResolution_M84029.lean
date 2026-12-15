import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsCommonNumberField_M94334
import R.ExistsAlgebraicallyClosedLift_M27521
import R.SchemeConstructionAux_M59081
import R.SchemeResolutionProperty_M25534
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem transform_cancel_generator {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1))
    (hf : t * f ∈ (transform_ideal_sheaf π Z D).ideal V) :
    f ∈ (transform_ideal_sheaf π Z D).ideal V := by
  obtain ⟨n, hn⟩ := (mem_transform_ideal π Z D V t ht (t * f)).mp hf
  refine (mem_transform_ideal π Z D V t ht f).mpr ⟨n + 1, ?_⟩
  rw [pow_succ, mul_assoc]
  exact hn

private theorem exists_principal_restriction {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (e : (V : X.Opens) ≤ (U : X.Opens)) (t : Γ(X, (U : X.Opens)))
    (ht : I.ideal U = Ideal.span {t}) :
    ∃ t' : Γ(X, (V : X.Opens)), I.ideal V = Ideal.span {t'} := by
  have e' : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) := e
  have h := Scheme.IdealSheafData.comap_ideal_affine I (𝟙 X) U V e'
  rw [Scheme.IdealSheafData.comap_id] at h
  refine ⟨(Scheme.Hom.appLE (𝟙 X) (U : X.Opens) (V : X.Opens) e').hom t, ?_⟩
  rw [h, ht, Ideal.map_span, Set.image_singleton]

private theorem restrict_non_zero_divisor_basic_open {W : Scheme.{u}} (P : W.affineOpens)
    (d : Γ(W, (P : W.Opens))) {u : Γ(W, (P : W.Opens))}
    (hu : u ∈ nonZeroDivisors Γ(W, (P : W.Opens))) :
    (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) := by
  have := P.2.isLocalization_basicOpen d
  have halg : (algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d))
      = (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom := rfl
  have h : algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d) u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) :=
    IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers d)
      (S := Γ(W, W.basicOpen d)) hu
  rwa [halg] at h

private theorem regular_of_dvd_regular {R : Type u} [CommRing R] {a b : R}
    (hb : b ∈ nonZeroDivisors R) (hab : a ∣ b) : a ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := hab
  have key : ∀ z : R, a * z = 0 → z = 0 := by
    intro z hz
    refine (mem_nonZeroDivisors_iff.mp hb).1 z ?_
    rw [hc, mul_assoc, mul_comm c z, ← mul_assoc, hz, zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

private theorem section_eq_zero_of_locally_zero {W : Scheme.{u}} (U : W.Opens) (x : Γ(W, U))
    (h : ∀ w ∈ U, ∃ (P : W.Opens) (hP : P ≤ U), w ∈ P ∧
      (W.presheaf.map (homOfLE hP).op).hom x = 0) : x = 0 := by
  classical
  choose P hP hmem house_zero_2 using h
  refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf
    (fun w : { w : ↥W // w ∈ U } => P w.1 w.2) U
    (fun w => homOfLE (hP w.1 w.2)) ?_ x 0 ?_
  · exact fun w hw => Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hmem w hw⟩
  · intro w
    rw [map_zero]
    exact house_zero_2 w.1 w.2

theorem ker_le_ker_transform {X X₁ S : Scheme.{u}}
    (j : S ⟶ X) (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    j.ker ≤ ((transform_ideal_sheaf π Z j.ker).subschemeι ≫ π).ker := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le]
  exact comap_le_transform_1 π Z j.ker

theorem exists_transform_lift_1 {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (transform_ideal_sheaf π Z j.ker).subscheme ⟶ S,
      q ≫ j = (transform_ideal_sheaf π Z j.ker).subschemeι ≫ π :=
  ⟨AlgebraicGeometry.IsClosedImmersion.lift j ((transform_ideal_sheaf π Z j.ker).subschemeι ≫ π)
      (ker_le_ker_transform j π Z),
    AlgebraicGeometry.IsClosedImmersion.lift_fac j _ _⟩

def transformed_subscheme_morphism {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    (transform_ideal_sheaf π Z j.ker).subscheme ⟶ S :=
  (exists_transform_lift_1 j π Z).choose

theorem strict_transform_inclusion_square {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    transformed_subscheme_morphism j π Z ≫ j = (transform_ideal_sheaf π Z j.ker).subschemeι ≫ π :=
  (exists_transform_lift_1 j π Z).choose_spec

theorem ideal_morphism_base_change {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (h : ideal_morphism_condition π Z) :
    ideal_morphism_condition (transformed_subscheme_morphism j π Z) (Z.comap j) := by
  have : QuasiCompact (ideal_subscheme_inclusion π Z j.ker) :=
    SchemeGeometry_7.quasi_compact_ideal_inclusion π Z j.ker
  have hcomap : (Z.comap j).comap (transformed_subscheme_morphism j π Z)
      = (Z.comap π).comap (transform_ideal_sheaf π Z j.ker).subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, strict_transform_inclusion_square,
      Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomap]
    intro x
    obtain ⟨V, t, hxV, -, h_arg_13994⟩ := h.1 ((transform_ideal_sheaf π Z j.ker).subschemeι.base x)
    refine ⟨⟨(transform_ideal_sheaf π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
      V.2.preimage (transform_ideal_sheaf π Z j.ker).subschemeι⟩,
      ((transform_ideal_sheaf π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t, hxV, ?_, ?_⟩
    · have key : ∀ z : Γ((transform_ideal_sheaf π Z j.ker).subscheme,
          (transform_ideal_sheaf π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens)),
          z * ((transform_ideal_sheaf π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t = 0 → z = 0 := by
        intro z hz
        have hinj : Function.Injective
            ⇑(((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom.hom) := by
          intro A B hAB
          have h1 : ((((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom ≫
              ((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).inv).hom) A
              = ((((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom ≫
              ((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).inv).hom) B := by
            simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hAB]
          simpa using h1
        have h_loc_17740 : ((transform_ideal_sheaf π Z j.ker).subschemeι.app (V : X₁.Opens))
            ≫ ((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom
            = CommRingCat.ofHom (Ideal.Quotient.mk ((transform_ideal_sheaf π Z j.ker).ideal V)) := by
          rw [Scheme.IdealSheafData.subschemeι_app, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
        have hft : (((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom.hom)
            (((transform_ideal_sheaf π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t)
            = Ideal.Quotient.mk ((transform_ideal_sheaf π Z j.ker).ideal V) t := by
          have h2 : ((((transform_ideal_sheaf π Z j.ker).subschemeι.app (V : X₁.Opens))
              ≫ ((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom).hom) t
              = (((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom.hom)
                (((transform_ideal_sheaf π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) := by
            rw [CommRingCat.hom_comp]; rfl
          rw [← h2, h_loc_17740]
          rfl
        obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective
          ((((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom.hom) z)
        have h1 : (((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom.hom) z *
            (((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom.hom)
              (((transform_ideal_sheaf π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) = 0 := by
          rw [← map_mul, hz, map_zero]
        rw [hft, ← hz₀] at h1
        have h2 : Ideal.Quotient.mk ((transform_ideal_sheaf π Z j.ker).ideal V) (z₀ * t) = 0 := by
          rw [map_mul]; exact h1
        have h3 : z₀ * t ∈ (transform_ideal_sheaf π Z j.ker).ideal V :=
          (Ideal.Quotient.eq_zero_iff_mem).mp h2
        have h4 : z₀ ∈ (transform_ideal_sheaf π Z j.ker).ideal V :=
          transform_cancel_generator π Z j.ker V t h_arg_13994 z₀ (by rwa [mul_comm] at h3)
        have h5 : (((transform_ideal_sheaf π Z j.ker).subschemeObjIso V).hom.hom) z = 0 := by
          rw [← hz₀]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr h4
        refine hinj ?_
        rw [h5, map_zero]
      rw [mem_nonZeroDivisors_iff]
      exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩
    · rw [Scheme.IdealSheafData.comap_ideal_affine (Z.comap π)
          (transform_ideal_sheaf π Z j.ker).subschemeι V
          ⟨(transform_ideal_sheaf π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
            V.2.preimage (transform_ideal_sheaf π Z j.ker).subschemeι⟩ le_rfl,
        h_arg_13994, Ideal.map_span, Scheme.Hom.appLE_eq_app, Set.image_singleton]
  · intro W g hg
    have h_loc_12075 : ideal_sheaf_condition_3 (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨a, h_arg_10804⟩ : ∃ a : W ⟶ X₁, a ≫ π = g ≫ j :=
      ⟨h.lift (g ≫ j) h_loc_12075, h.free_algebra_lift_comp (g ≫ j) h_loc_12075⟩
    have h_loc_16771 : (Z.comap j).comap g = (Z.comap π).comap a := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_arg_10804]
    have h_loc_24968 : (j.ker).comap π ≤ Scheme.Hom.ker a := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, h_arg_10804]
      apply Scheme.Hom.le_ker_comp
    have h_le_6901 : transform_ideal_sheaf π Z j.ker ≤ Scheme.Hom.ker a := by
      have exists_det_difference_representation : Scheme.Hom.ker a = Scheme.IdealSheafData.ofIdeals
          (fun U : X₁.affineOpens => RingHom.ker ((a.app (U : X₁.Opens)).hom)) := rfl
      rw [exists_det_difference_representation, Scheme.IdealSheafData.le_ofIdeals_iff]
      intro V s hs
      rw [RingHom.mem_ker]
      refine section_eq_zero_of_locally_zero (a ⁻¹ᵁ (V : X₁.Opens)) ((a.app (V : X₁.Opens)).hom s) ?_
      intro w hw
      obtain ⟨V₀, t₀, h_arg_8601, -, h_arg_13778⟩ := h.1 (a.base w)
      obtain ⟨c, hcle, hme_104⟩ :=
        V.2.exists_basicOpen_le (⟨a.base w, h_arg_8601⟩ : ↥(V₀ : X₁.Opens)) hw
      obtain ⟨P₀, u, h_arg_11490, h_arg_14241, h_arg_2218⟩ := hg w
      have hwc : w ∈ a ⁻¹ᵁ (X₁.basicOpen c) := hme_104
      obtain ⟨d, h_le_4336, hdmem⟩ :=
        P₀.2.exists_basicOpen_le (⟨w, hwc⟩ : ↥(a ⁻¹ᵁ (X₁.basicOpen c))) h_arg_11490
      have h_loc_707 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
          ≤ ((V₀ : X₁.affineOpens) : X₁.Opens) := hcle
      have h_loc_11482 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens)
          ≤ a ⁻¹ᵁ ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) := h_le_4336
      have h_loc_15150 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens) ≤ a ⁻¹ᵁ (V : X₁.Opens) :=
        fun z hz => X₁.basicOpen_le c (h_le_4336 hz)
      have h_loc_16063 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) ≤ (V : X₁.Opens) :=
        X₁.basicOpen_le c
      obtain ⟨t', ht'⟩ :=
        exists_principal_restriction (Z.comap π) V₀ (X₁.affineBasicOpen c) h_loc_707 t₀ h_arg_13778
      have hs₁ : (X₁.presheaf.map (homOfLE h_loc_16063).op).hom s
          ∈ (transform_ideal_sheaf π Z j.ker).ideal (X₁.affineBasicOpen c) := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen]
        exact Ideal.mem_map_of_mem _ hs
      obtain ⟨n, hn⟩ := (mem_transform_ideal π Z j.ker (X₁.affineBasicOpen c) t' ht'
        ((X₁.presheaf.map (homOfLE h_loc_16063).op).hom s)).mp hs₁
      have h_loc_11460 : (a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_loc_16063).op).hom s) = 0 := by
        have h1 := (Scheme.IdealSheafData.le_def.mp h_loc_24968) (X₁.affineBasicOpen c) hn
        exact RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le a _ h1)
      have hφ : Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482
          = a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ≫ W.presheaf.map (homOfLE h_loc_11482).op := rfl
      have h_loc_23252 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_loc_16063).op).hom s) = 0 := by
        rw [hφ, CommRingCat.hom_comp, RingHom.comp_apply, h_loc_11460, map_zero]
      have h_loc_12533 : ((Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom t') ^ n *
          (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom
            ((X₁.presheaf.map (homOfLE h_loc_16063).op).hom s) = 0 := by
        rw [← map_pow, ← map_mul]
        exact h_loc_23252
      have h_mem_1023 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u} := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen, ← h_loc_16771, h_arg_2218, Ideal.map_span,
          Set.image_singleton]
      have h_loc_20592 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom t'} := by
        rw [Scheme.IdealSheafData.comap_ideal_affine (Z.comap π) a
            (X₁.affineBasicOpen c) (W.affineBasicOpen d) h_loc_11482, ht', Ideal.map_span,
          Set.image_singleton]
      have h_loc_15527 : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
          ∈ nonZeroDivisors _ := restrict_non_zero_divisor_basic_open P₀ d h_arg_14241
      have hdvd : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom t' ∣
          (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u := by
        have hmem : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
            ∈ Ideal.span {(Scheme.Hom.appLE a
                ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom t'} := by
          rw [← h_loc_20592, h_mem_1023]
          exact Ideal.mem_span_singleton_self _
        exact Ideal.mem_span_singleton.mp hmem
      have h_loc_20495 := regular_of_dvd_regular h_loc_15527 hdvd
      have h_loc_16283 := Submonoid.pow_mem (nonZeroDivisors _) h_loc_20495 n
      have h_le_4222 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom
          ((X₁.presheaf.map (homOfLE h_loc_16063).op).hom s) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_loc_16283).1 _ h_loc_12533
      refine ⟨((W.affineBasicOpen d : W.affineOpens) : W.Opens), h_loc_15150, hdmem, ?_⟩
      have hsplit := Scheme.Hom.map_appLE a h_loc_11482 (homOfLE h_loc_16063).op
      have h0 : ((X₁.presheaf.map (homOfLE h_loc_16063).op
            ≫ Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_11482).hom) s = 0 := by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact h_le_4222
      rw [hsplit] at h0
      have h_loc_5482 : (W.presheaf.map (homOfLE h_loc_15150).op).hom ((a.app (V : X₁.Opens)).hom s)
          = (Scheme.Hom.appLE a (V : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_loc_15150).hom s := rfl
      rw [h_loc_5482]
      exact h0
    have h_loc_17809 : Scheme.Hom.ker (transform_ideal_sheaf π Z j.ker).subschemeι
        ≤ Scheme.Hom.ker a := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    have h_loc_2685 : AlgebraicGeometry.IsClosedImmersion.lift
        (transform_ideal_sheaf π Z j.ker).subschemeι a h_loc_17809
        ≫ (transform_ideal_sheaf π Z j.ker).subschemeι = a :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift
      (transform_ideal_sheaf π Z j.ker).subschemeι a h_loc_17809, ?_, ?_⟩
    · have hfac : (AlgebraicGeometry.IsClosedImmersion.lift
          (transform_ideal_sheaf π Z j.ker).subschemeι a h_loc_17809
          ≫ transformed_subscheme_morphism j π Z) ≫ j = g ≫ j := by
        rw [Category.assoc, strict_transform_inclusion_square, ← Category.assoc, h_loc_2685, h_arg_10804]
      exact (cancel_mono j).mp hfac
    · intro y hy
      have h1 : (y ≫ (transform_ideal_sheaf π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [Category.assoc, ← strict_transform_inclusion_square, ← Category.assoc, hy]
      have h2 : ((AlgebraicGeometry.IsClosedImmersion.lift
          (transform_ideal_sheaf π Z j.ker).subschemeι a h_loc_17809)
          ≫ (transform_ideal_sheaf π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [h_loc_2685, h_arg_10804]
      have h3 := h.lift_unique_1 h_loc_12075 h1 h2
      exact (cancel_mono (transform_ideal_sheaf π Z j.ker).subschemeι).mp h3

theorem locally_noetherian_of_ideal_morphism {X X₁ : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : ideal_morphism_condition π Z) : AlgebraicGeometry.IsLocallyNoetherian X₁ := by
  have : AlgebraicGeometry.IsProper π := scheme_construction_aux X X₁ π Z h
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian π

theorem scheme_resolution : scheme_resolution_property_3.{u} := by
  intro X X₁ S hX j hj π Z hπ _
  have := hX
  have := hj
  have := locally_noetherian_of_ideal_morphism π Z hπ
  exact ⟨transformed_subscheme_morphism j π Z, strict_transform_inclusion_square j π Z,
    ideal_morphism_base_change j π Z hπ⟩

theorem ideal_morphism_closed_immersion_comparison {X X₁ S T : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (hπ : ideal_morphism_condition π Z)
    (ι : T ⟶ X₁) [AlgebraicGeometry.IsClosedImmersion ι]
    (hι : ι.ker = transform_ideal_sheaf π Z j.ker) (ψ : T ⟶ S)
    (hψ : ψ ≫ j = ι ≫ π) :
    ideal_morphism_condition ψ (Z.comap j) := by
  have h_loc_17809 : Scheme.Hom.ker (transform_ideal_sheaf π Z j.ker).subschemeι = Scheme.Hom.ker ι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hι]
  have hu : AlgebraicGeometry.IsClosedImmersion.lift
      (transform_ideal_sheaf π Z j.ker).subschemeι ι (le_of_eq h_loc_17809)
      ≫ (transform_ideal_sheaf π Z j.ker).subschemeι = ι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have wed_100 : AlgebraicGeometry.IsClosedImmersion.lift ι
      (transform_ideal_sheaf π Z j.ker).subschemeι (le_of_eq h_loc_17809.symm) ≫ ι
      = (transform_ideal_sheaf π Z j.ker).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift
      (transform_ideal_sheaf π Z j.ker).subschemeι ι (le_of_eq h_loc_17809)) := by
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift ι
      (transform_ideal_sheaf π Z j.ker).subschemeι (le_of_eq h_loc_17809.symm), ?_, ?_⟩
    · refine (cancel_mono ι).mp ?_
      rw [Category.assoc, wed_100, hu, Category.id_comp]
    · refine (cancel_mono (transform_ideal_sheaf π Z j.ker).subschemeι).mp ?_
      rw [Category.assoc, hu, wed_100, Category.id_comp]
  refine ideal_morphism_of_iso ψ (transformed_subscheme_morphism j π Z)
    (AlgebraicGeometry.IsClosedImmersion.lift
      (transform_ideal_sheaf π Z j.ker).subschemeι ι (le_of_eq h_loc_17809)) ?_ (Z.comap j)
    (ideal_morphism_base_change j π Z hπ)
  refine (cancel_mono j).mp ?_
  rw [Category.assoc, strict_transform_inclusion_square, ← Category.assoc, hu, hψ]

theorem ideal_morphism_id_of_top {W : Scheme.{u}} (J : W.IdealSheafData) (blo_104 : J = ⊤) :
    ideal_morphism_condition (𝟙 W) J := by
  subst blo_104
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_id]
    exact top_ideal_sheaf_condition W
  · intro V g hg
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [Category.comp_id] at hy
    exact hy

end SchemeGeometry_7

end
