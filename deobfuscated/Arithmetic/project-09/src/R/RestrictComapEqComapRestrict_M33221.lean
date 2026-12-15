import Mathlib
import R.SupportSubschemeOpenIdeal_M38065
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem exists_comap_subscheme_map {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (Z.comap g).subscheme ⟶ Z.subscheme,
      q ≫ Z.subschemeι = (Z.comap g).subschemeι ≫ g := by
  have : IsClosedImmersion (Limits.pullback.fst g Z.subschemeι) := inferInstance
  have hle : Scheme.Hom.ker (Limits.pullback.fst g Z.subschemeι) ≤
      Scheme.Hom.ker (Z.comap g).subschemeι :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι (Z.comap g)).symm
  refine ⟨IsClosedImmersion.lift (Limits.pullback.fst g Z.subschemeι)
      (Z.comap g).subschemeι hle ≫ Limits.pullback.snd g Z.subschemeι, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
    IsClosedImmersion.lift_fac]

def comap_subscheme_map {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    (Z.comap g).subscheme ⟶ Z.subscheme :=
  (exists_comap_subscheme_map g Z).choose

@[reassoc]
theorem comap_subscheme_map_comp {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    comap_subscheme_map g Z ≫ Z.subschemeι = (Z.comap g).subschemeι ≫ g :=
  (exists_comap_subscheme_map g Z).choose_spec

private theorem comap_subscheme_pullback_iso {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData)
    (e : (Z.comap g).subscheme ≅ Limits.pullback g Z.subschemeι)
    (he : e.hom ≫ Limits.pullback.fst g Z.subschemeι = (Z.comap g).subschemeι)
    (q : (Z.comap g).subscheme ⟶ Z.subscheme)
    (hq : q ≫ Z.subschemeι = (Z.comap g).subschemeι ≫ g) :
    AlgebraicGeometry.Flat q := by
  have hq' : q = e.hom ≫ Limits.pullback.snd g Z.subschemeι := by
    rw [← cancel_mono Z.subschemeι, hq, Category.assoc, ← Limits.pullback.condition,
      ← Category.assoc, he]
  rw [hq']
  infer_instance

theorem flat_comap_subscheme_map {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData) :
    AlgebraicGeometry.Flat (comap_subscheme_map g Z) := by
  refine comap_subscheme_pullback_iso g Z (Scheme.IdealSheafData.comapIso ..) ?_ _
    (comap_subscheme_map_comp g Z)
  exact Scheme.IdealSheafData.comapIso_hom_fst ..

instance flat_comap_subscheme_map_1 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData) :
    AlgebraicGeometry.Flat (comap_subscheme_map g Z) :=
  flat_comap_subscheme_map g Z

theorem comap_subscheme_map_commutes {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData)
    (y : (Z.comap g).subscheme) :
    Z.subschemeι.base ((comap_subscheme_map g Z).base y) =
      g.base ((Z.comap g).subschemeι.base y) := by
  have h := comap_subscheme_map_comp g Z
  have h2 : (comap_subscheme_map g Z ≫ Z.subschemeι).base y
      = ((Z.comap g).subschemeι ≫ g).base y := by rw [h]
  simpa using h2

theorem lift_generalization_subscheme {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData)
    (y : (Z.comap g).subscheme) (x : Z.subscheme)
    (hx : x ⤳ (comap_subscheme_map g Z).base y) :
    ∃ y' : (Z.comap g).subscheme, y' ⤳ y ∧ (comap_subscheme_map g Z).base y' = x := by
  exact AlgebraicGeometry.Flat.generalizingMap (comap_subscheme_map g Z) hx

theorem specializes_mem_connected_component {α : Type*} [TopologicalSpace α] {x y z : α}
    (hy : y ∈ connectedComponent x) (h : y ⤳ z) : z ∈ connectedComponent x := by
  have hzy : z ∈ closure ({y} : Set α) := specializes_iff_mem_closure.mp h
  have hpc : _root_.IsPreconnected (closure ({y} : Set α)) :=
    (isPreconnected_singleton : _root_.IsPreconnected ({y} : Set α)).closure
  have hsub : closure ({y} : Set α) ⊆ connectedComponent y :=
    hpc.subset_connectedComponent (subset_closure (Set.mem_singleton y))
  have hz : z ∈ connectedComponent y := hsub hzy
  rwa [← connectedComponent_eq hy] at hz

private theorem ideal_eq_of_comap_inclusion_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V : X.Opens) (hV : IsAffineOpen V) (hIJ : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have main : ∀ W : X.affineOpens, (W : X.Opens) = V → I.ideal W = J.ideal W →
      I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
    rintro ⟨W, h_loc_20194⟩ rfl hW
    exact hW
  refine main ⟨V.ι ''ᵁ (⊤ : V.toScheme.Opens),
    (isAffineOpen_top V.toScheme).image_of_isOpenImmersion V.ι⟩
    (Scheme.Opens.ι_image_top V) ?_
  have h3 : (I.comap V.ι).ideal ⟨⊤, isAffineOpen_top _⟩
      = (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top _⟩ := by rw [hIJ]
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h3
  have local_valuation_transfer_of_variable_family : (CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).inv).comp
      (CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom)
      = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom_inv_id,
      CommRingCat.hom_id]
  have hsurj : Function.Surjective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).inv) := fun y =>
    ⟨CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom y,
      DFunLike.congr_fun local_valuation_transfer_of_variable_family y⟩
  exact Ideal.comap_injective_of_surjective _ hsurj h3

private theorem span_eq_top_of_basic_open_cover_2 {X : Scheme.{u}} (W : X.affineOpens)
    (S : Set Γ(X, (W : X.Opens)))
    (hcov : ∀ x ∈ (W : X.Opens), ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← W.2.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, (W : X.Opens)))) ?_
  rw [SetLike.le_def]
  intro x hx
  obtain ⟨f, bracket_cartan_lowering, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, bracket_cartan_lowering⟩, hxf⟩

private theorem mem_ideal_of_basic_open_eq {X : Scheme.{u}}
    (A B : X.IdealSheafData) (W : X.affineOpens)
    (f : Γ(X, (W : X.Opens)))
    (hf : A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f))
    (s : Γ(X, (W : X.Opens))) (hs : s ∈ A.ideal W) :
    ∃ n : ℕ, f ^ n * s ∈ B.ideal W := by
  have := W.2.isLocalization_basicOpen f
  have hA := A.map_ideal_basicOpen W f
  have hB := B.map_ideal_basicOpen W f
  rw [hf, ← hB] at hA
  have halg : (algebraMap Γ(X, (W : X.Opens)) Γ(X, X.basicOpen f))
      = CommRingCat.Hom.hom (X.presheaf.map (homOfLE (X.basicOpen_le f)).op) := rfl
  have hmem : (algebraMap Γ(X, (W : X.Opens)) Γ(X, X.basicOpen f)) s
      ∈ Ideal.map (algebraMap Γ(X, (W : X.Opens)) Γ(X, X.basicOpen f)) (B.ideal W) := by
    rw [halg, ← hA]
    exact Ideal.mem_map_of_mem _ hs
  obtain ⟨⟨y, m⟩, h_loc_22616⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(X, X.basicOpen f)).mp hmem
  rw [← map_mul] at h_loc_22616
  obtain ⟨c, hc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp h_loc_22616
  obtain ⟨n1, hn1⟩ := (Submonoid.mem_powers_iff (m : Γ(X, (W : X.Opens))) f).mp m.2
  obtain ⟨power_growth_estimate_of_le_pow, hn2⟩ := (Submonoid.mem_powers_iff (c : Γ(X, (W : X.Opens))) f).mp c.2
  refine ⟨power_growth_estimate_of_le_pow + n1, ?_⟩
  have hrw : f ^ (power_growth_estimate_of_le_pow + n1) * s
      = (c : Γ(X, (W : X.Opens))) * (s * (m : Γ(X, (W : X.Opens)))) := by
    rw [← hn1, ← hn2]; ring
  rw [hrw, hc]
  exact Ideal.mul_mem_left _ _ y.2

private theorem ideal_le_of_basic_open_eq {X : Scheme.{u}} (A B : X.IdealSheafData)
    (W : X.affineOpens)
    (hcov : ∀ x ∈ (W : X.Opens), ∃ f : Γ(X, (W : X.Opens)), x ∈ X.basicOpen f ∧
      A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f)) :
    A.ideal W ≤ B.ideal W := by
  intro s hs
  have hlo_136 : Ideal.span {f : Γ(X, (W : X.Opens)) |
      A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f)} = ⊤ := by
    refine span_eq_top_of_basic_open_cover_2 W _ (fun x hx => ?_)
    obtain ⟨f, hxf, hf⟩ := hcov x hx
    exact ⟨f, hf, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hlo_136 s ?_
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := mem_ideal_of_basic_open_eq A B W f hf s hs
  exact ⟨n, by rwa [smul_eq_mul]⟩

theorem ideal_sheaf_ext_affine_1 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ restrict_ideal_sheaf I U = restrict_ideal_sheaf J U) : I = J := by
  have hloc : ∀ W : X.affineOpens, ∀ x ∈ (W : X.Opens),
      ∃ f : Γ(X, (W : X.Opens)), x ∈ X.basicOpen f ∧
        I.ideal (X.affineBasicOpen f) = J.ideal (X.affineBasicOpen f) := by
    intro W x hx
    obtain ⟨U, hxU, hU⟩ := h x
    have hU' : I.comap U.ι = J.comap U.ι := hU
    obtain ⟨f, hfU, hxf⟩ := W.2.exists_basicOpen_le (⟨x, hxU⟩ : ↥U) hx
    refine ⟨f, hxf, ?_⟩
    have hbo : I.comap (X.basicOpen f).ι = J.comap (X.basicOpen f).ι := by
      rw [← Scheme.homOfLE_ι X hfU, Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_comp, hU']
    exact ideal_eq_of_comap_inclusion_eq I J (X.basicOpen f) (W.2.basicOpen f) hbo
  refine Scheme.IdealSheafData.ext
    (funext fun W => le_antisymm (ideal_le_of_basic_open_eq I J W (hloc W)) ?_)
  refine ideal_le_of_basic_open_eq J I W (fun x hx => ?_)
  obtain ⟨f, hxf, hf⟩ := hloc W x hx
  exact ⟨f, hxf, hf.symm⟩

theorem component_locus_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData)
    (A : Set X) (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (y : (Z.comap g).subscheme) (hy : (comap_subscheme_map g Z).base y ∈ W) : y ∈ W' := by
  have hcont : Continuous ⇑(comap_subscheme_map g Z).base :=
    (comap_subscheme_map g Z).base.hom.continuous
  have h_loc_1835 : connectedComponent ((comap_subscheme_map g Z).base y) ⊆ ⇑Z.subschemeι.base ⁻¹' A := by
    have h0 : (comap_subscheme_map g Z).base y ∈ (W : Set Z.subscheme) := hy
    rw [hW] at h0
    exact h0
  have h_loc_2541 : ⇑(comap_subscheme_map g Z).base '' connectedComponent y ⊆
      connectedComponent ((comap_subscheme_map g Z).base y) :=
    IsPreconnected.subset_connectedComponent
      (isPreconnected_connectedComponent.image _ hcont.continuousOn)
      ⟨y, mem_connectedComponent, rfl⟩
  have hmem : y ∈ (W' : Set (Z.comap g).subscheme) := by
    rw [hW']
    intro z hz
    have h1 : (comap_subscheme_map g Z).base z ∈
        connectedComponent ((comap_subscheme_map g Z).base y) := h_loc_2541 ⟨z, hz, rfl⟩
    have h2 : Z.subschemeι.base ((comap_subscheme_map g Z).base z) ∈ A := h_loc_1835 h1
    rw [comap_subscheme_map_commutes g Z z] at h2
    exact h2
  exact hmem

theorem component_open_base_change {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData)
    (A : Set X) (hA : IsClosed A) (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (hirr : ∀ w : Z.subscheme, IsIrreducible (connectedComponent w))
    (y : (Z.comap g).subscheme) (hy : y ∈ W') : (comap_subscheme_map g Z).base y ∈ W := by
  have h_subset_1 : connectedComponent y ⊆
      ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A) := by
    have h0 : y ∈ (W' : Set (Z.comap g).subscheme) := hy
    rw [hW'] at h0
    exact h0
  have hcont : Continuous ⇑Z.subschemeι.base := Z.subschemeι.base.hom.continuous
  have hmem : (comap_subscheme_map g Z).base y ∈ (W : Set Z.subscheme) := by
    rw [hW]
    have hC : IsIrreducible (connectedComponent ((comap_subscheme_map g Z).base y)) :=
      hirr ((comap_subscheme_map g Z).base y)
    obtain ⟨η, h_mem_1686, h_loc_21340⟩ :
        ∃ η, η ∈ connectedComponent ((comap_subscheme_map g Z).base y) ∧
          ∀ z ∈ connectedComponent ((comap_subscheme_map g Z).base y), η ⤳ z :=
      ⟨hC.genericPoint, (hC.isGenericPoint_genericPoint isClosed_connectedComponent).mem,
        fun z hz => (hC.isGenericPoint_genericPoint isClosed_connectedComponent).specializes hz⟩
    have h_loc_13378 : η ⤳ (comap_subscheme_map g Z).base y := h_loc_21340 _ mem_connectedComponent
    obtain ⟨y', h_arg_13560, h_arg_13427⟩ := lift_generalization_subscheme g Z y η h_loc_13378
    have h_mem_2063 : y' ∈ connectedComponent y := by
      have h1 : y ∈ connectedComponent y' :=
        specializes_mem_connected_component mem_connectedComponent h_arg_13560
      rw [← connectedComponent_eq h1]
      exact mem_connectedComponent
    have h3 : y' ∈ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A) := h_subset_1 h_mem_2063
    have h_loc_24669 : g.base ((Z.comap g).subschemeι.base y') ∈ A := h3
    have h4 : Z.subschemeι.base η ∈ A := by
      rw [← h_arg_13427, comap_subscheme_map_commutes g Z y']
      exact h_loc_24669
    intro x hx
    have hx2 : η ⤳ x := h_loc_21340 x hx
    have hx3 : Z.subschemeι.base η ⤳ Z.subschemeι.base x := hx2.map hcont
    exact hx3.mem_closed hA h4
  exact hmem

private theorem restrict_comap_eq_comap_restrict {X Y : Scheme.{u}} (g : Y ⟶ X)
    (I : X.IdealSheafData) (U : X.Opens) :
    restrict_ideal_sheaf (I.comap g) (g ⁻¹ᵁ U) = (restrict_ideal_sheaf I U).comap (g ∣_ U) := by
  rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem component_open_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (h_cont_42 : IsClosed (W : Set Z.subscheme))
    (h_loc_22945 : IsClosed (W' : Set (Z.comap g).subscheme))
    (hirr : ∀ w : Z.subscheme, IsIrreducible (connectedComponent w)) :
    ideal_sheaf_of_subscheme_open (Z.comap g) W' = (ideal_sheaf_of_subscheme_open Z W).comap g := by
  apply ideal_sheaf_ext_affine_1
  intro y
  by_cases hy : g.base y ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨U, hxU, hUW⟩ := exists_open_preimage_le Z W (g.base y) hy
    refine ⟨g ⁻¹ᵁ U, hxU, ?_⟩
    have hsub : ((Z.comap g).subschemeι ⁻¹ᵁ (g ⁻¹ᵁ U)) ≤ W' := by
      intro y' hy'
      have h0 : g.base ((Z.comap g).subschemeι.base y') ∈ U := hy'
      have h1 : (comap_subscheme_map g Z).base y' ∈ (Z.subschemeι ⁻¹ᵁ U) := by
        show Z.subschemeι.base ((comap_subscheme_map g Z).base y') ∈ U
        rw [comap_subscheme_map_commutes g Z y']
        exact h0
      exact component_locus_comap g Z A W W' hW hW' y' (hUW h1)
    have e1 : restrict_ideal_sheaf (ideal_sheaf_of_subscheme_open (Z.comap g) W') (g ⁻¹ᵁ U)
        = restrict_ideal_sheaf (Z.comap g) (g ⁻¹ᵁ U) :=
      restrict_subscheme_open_eq (Z.comap g) W' h_loc_22945 (g ⁻¹ᵁ U) hsub
    have e2 : restrict_ideal_sheaf (ideal_sheaf_of_subscheme_open Z W) U = restrict_ideal_sheaf Z U :=
      restrict_subscheme_open_eq Z W h_cont_42 U hUW
    rw [e1, restrict_comap_eq_comap_restrict g Z U,
      restrict_comap_eq_comap_restrict g (ideal_sheaf_of_subscheme_open Z W) U, e2]
  · obtain ⟨U, hxU, h_ne_zero_462⟩ := exists_open_disjoint_subscheme Z W h_cont_42 (g.base y) hy
    refine ⟨g ⁻¹ᵁ U, hxU, ?_⟩
    have e1 : restrict_ideal_sheaf (ideal_sheaf_of_subscheme_open (Z.comap g) W') (g ⁻¹ᵁ U) = ⊤ := by
      refine restrict_subscheme_open_eq_top (Z.comap g) W' h_loc_22945 (g ⁻¹ᵁ U) ?_
      intro w' hw'
      have hw : (comap_subscheme_map g Z).base w' ∈ W :=
        component_open_base_change g Z A hA W W' hW hW' hirr w' hw'
      have h2 := h_ne_zero_462 _ hw
      rw [comap_subscheme_map_commutes g Z w'] at h2
      exact h2
    have e2 : restrict_ideal_sheaf (ideal_sheaf_of_subscheme_open Z W) U = ⊤ :=
      restrict_subscheme_open_eq_top Z W h_cont_42 U h_ne_zero_462
    rw [e1, restrict_comap_eq_comap_restrict g (ideal_sheaf_of_subscheme_open Z W) U, e2]
    simp

end SchemeGeometry_7

end
