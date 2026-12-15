import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransformEqComapConstruction_M47406
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.SchemeResolution_M84029
import R.PullbackChartCoordinateDivisor_M58397
import R.BlowupChartCoordinateApply_M68617
import R.ExistsLocalSectionRefinement_M69369
import R.TransformBoundaryLength_M82921
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem iso_inv_surjective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨CommRingCat.Hom.hom e.hom a, ?_⟩
  simp

private theorem subscheme_app_surjective {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    Function.Surjective (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) := by
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.coe_comp]
  exact (iso_inv_surjective (I.subschemeObjIso U)).comp Ideal.Quotient.mk_surjective

theorem locally_noetherian_subscheme_1 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun U : Y.affineOpens =>
      (⟨I.subschemeι ⁻¹ᵁ (U : Y.Opens), affine_preimage_subscheme I U.2⟩ :
        I.subscheme.affineOpens)) ?_ ?_
  · ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : I.subschemeι.base x ∈ (⨆ V : Y.affineOpens, (V : Y.Opens)) := by
      rw [iSup_affineOpens_eq_top Y]
      trivial
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨V, hV⟩
  · intro U
    have := IsLocallyNoetherian.component_noetherian U
    exact isNoetherianRing_of_surjective _ _ _ (subscheme_app_surjective I U)

theorem not_mem_support_of_restrict_eq_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (U : Y.Opens) (x : Y) (hx : x ∈ U) (h : restrict_ideal_sheaf D U = ⊤) : x ∉ D.support :=
  Scheme.IdealSheafData.not_mem_support_of_comap_top D h hx

private theorem ideal_map_injective_of_retraction {R S : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ R)
    (hfg : f ≫ g = 𝟙 R) {I J : Ideal R}
    (hIJ : Ideal.map (CommRingCat.Hom.hom f) I = Ideal.map (CommRingCat.Hom.hom f) J) : I = J := by
  have key : ∀ K : Ideal R,
      Ideal.map (CommRingCat.Hom.hom g) (Ideal.map (CommRingCat.Hom.hom f) K) = K := by
    intro K
    rw [Ideal.map_map, ← CommRingCat.hom_comp, hfg, CommRingCat.hom_id, Ideal.map_id]
  rw [← key I, hIJ, key J]

private theorem presheaf_map_endo {Y : Scheme.{u}} {P : (Y.Opens)ᵒᵖ} (f : P ⟶ P) :
    Y.presheaf.map f = 𝟙 (Y.presheaf.obj P) := by
  have hf : f = 𝟙 P := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hf, CategoryTheory.Functor.map_id]

private theorem presheaf_map_cycle {Y : Scheme.{u}} {P Q R : (Y.Opens)ᵒᵖ}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ P) :
    (Y.presheaf.map f ≫ Y.presheaf.map g) ≫ Y.presheaf.map h = 𝟙 (Y.presheaf.obj P) := by
  rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
  exact presheaf_map_endo _

theorem affine_ideal_eq_of_restrict_eq {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (V : Y.affineOpens) (h : restrict_ideal_sheaf A (V : Y.Opens) = restrict_ideal_sheaf B (V : Y.Opens)) :
    A.ideal V = B.ideal V := by
  have : IsAffine (Scheme.Opens.toScheme (V : Y.Opens)) := V.2
  have e : (⊤ : (Scheme.Opens.toScheme (V : Y.Opens)).Opens) ≤
      Scheme.Opens.ι (V : Y.Opens) ⁻¹ᵁ (V : Y.Opens) := by
    intro x _
    exact x.2
  have h' : A.comap (Scheme.Opens.ι (V : Y.Opens)) = B.comap (Scheme.Opens.ι (V : Y.Opens)) := by
    simpa only [restrict_ideal_sheaf_eq_comap_1] using h
  have hA := AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine A
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  have hB := AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine B
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h'] at hA
  refine (ideal_map_injective_of_retraction
    (Scheme.Hom.appLE (Scheme.Opens.ι (V : Y.Opens)) (V : Y.Opens) ⊤ e)
    (Scheme.Opens.topIso (V : Y.Opens)).hom ?_ (hB.symm.trans hA)).symm
  simp [AlgebraicGeometry.Scheme.Hom.appLE]
  exact presheaf_map_cycle _ _ _

private def ideal_quotient_element {R : Type*} [CommRing R] (J : Ideal R) (x : R) : Ideal R where
  carrier := {r | r * x ∈ J}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * x ∈ J
    rw [add_mul]
    exact J.add_mem ha hb
  zero_mem' := by
    show (0 : R) * x ∈ J
    rw [zero_mul]
    exact J.zero_mem
  smul_mem' := fun c a ha => by
    show (c • a) * x ∈ J
    rw [smul_eq_mul, mul_assoc]
    exact J.mul_mem_left c ha

private theorem mem_ideal_quotient {R : Type*} [CommRing R] (J : Ideal R) (x r : R) :
    r ∈ ideal_quotient_element J x ↔ r * x ∈ J := Iff.rfl

private theorem exists_pow_mul_mem_of_localization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (J : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) J) : ∃ n : ℕ, f ^ n * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S] at hx
  obtain ⟨⟨a, m⟩, hxa⟩ := hx
  rw [← map_mul] at hxa
  obtain ⟨c, hcx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp hxa
  obtain ⟨q, hq⟩ := m.2
  obtain ⟨p, hp⟩ := c.2
  refine ⟨p + q, ?_⟩
  have key : f ^ (p + q) * x = (c : R) * (x * (m : R)) := by
    rw [← hp, ← hq]; ring
  rw [key, hcx]
  exact J.mul_mem_left _ a.2

private theorem ideal_le_of_restriction_eq {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, restrict_ideal_sheaf A (U i) = restrict_ideal_sheaf B (U i))
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := by
  intro x hx
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  obtain ⟨T, hT⟩ :
      ∃ T : Ideal ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens))),
        ∀ r, r ∈ T ↔ r * x ∈ B.ideal V :=
    ⟨ideal_quotient_element (B.ideal V) x, mem_ideal_quotient (B.ideal V) x⟩
  have hcover : (V : Y.Opens) ≤
      ⨆ g : (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))),
        Y.basicOpen (g : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    obtain ⟨f, h_le_7658, hyf⟩ := hV.exists_basicOpen_le (⟨y, hyi⟩ : ↥(U i)) hy
    have hAB : A.ideal (Y.affineBasicOpen f) = B.ideal (Y.affineBasicOpen f) :=
      affine_ideal_eq_of_restrict_eq A B (Y.affineBasicOpen f)
        (restrict_eq_of_le_1 h_le_7658 (h i))
    have := hV.isLocalization_basicOpen f
    have halg : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) =
        (Y.presheaf.map (CategoryTheory.homOfLE (Y.basicOpen_le f)).op).hom := rfl
    have hmem : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) x ∈
        Ideal.map (algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f)))) (B.ideal V) := by
      rw [halg, B.map_ideal_basicOpen V f, ← hAB, ← A.map_ideal_basicOpen V f]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_localization f (B.ideal V) x hmem
    have h_loc_1514 : f ^ (n + 1) ∈ T := by
      have hmul : f ^ (n + 1) * x ∈ B.ideal V := by
        have hfx : f ^ (n + 1) * x = f * (f ^ n * x) := by ring
        rw [hfx]
        exact Ideal.mul_mem_left _ _ hn
      exact (hT _).mpr hmul
    have hyg : y ∈ Y.basicOpen (f ^ (n + 1)) := by
      rw [AlgebraicGeometry.Scheme.basicOpen_pow]
      · exact hyf
      · exact Nat.succ_pos n
    exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), h_loc_1514⟩, hyg⟩
  have hlo_136 : Ideal.span (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp hcover
  have h_loc_13697 : T = ⊤ := by
    rw [← Ideal.span_eq T, hlo_136]
  have h1 : (1 : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) ∈ T := by
    rw [h_loc_13697]; exact Submodule.mem_top
  have h2 := (hT 1).mp h1
  rwa [one_mul] at h2

theorem ideal_sheaf_ext_of_cover {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, restrict_ideal_sheaf A (U i) = restrict_ideal_sheaf B (U i)) : A = B :=
  AlgebraicGeometry.Scheme.IdealSheafData.ext
    (funext fun V =>
      le_antisymm (ideal_le_of_restriction_eq A B U hU h V)
        (ideal_le_of_restriction_eq B A U hU (fun i => (h i).symm) V))

theorem ideal_eq_of_locally_eq {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (h : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧ restrict_ideal_sheaf A U = restrict_ideal_sheaf B U) : A = B := by
  choose U hxU hAB using h
  refine ideal_sheaf_ext_of_cover A B U ?_ hAB
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  exact Opens.mem_iSup.mpr ⟨x, hxU x⟩

private theorem restrict_subscheme_section_eq_zero {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : I.subscheme.Opens)
    (e : V ≤ (Opens.map I.subschemeι.base).obj (U : Y.Opens))
    {t : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))} (ht : t ∈ I.ideal U) :
    (CommRingCat.Hom.hom (I.subschemeι.appLE (U : Y.Opens) V e)) t = 0 := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) t = 0 := by
    rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  have hcomp : I.subschemeι.appLE (U : Y.Opens) V e =
      I.subschemeι.app (U : Y.Opens) ≫ I.subscheme.presheaf.map (homOfLE e).op := rfl
  rw [hcomp, CommRingCat.hom_comp, RingHom.comp_apply, happ, map_zero]

private theorem ideal_eq_top_of_one_eq_zero {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens)
    (h1 : (1 : ↑(I.subscheme.presheaf.obj
      (Opposite.op ((Opens.map I.subschemeι.base).obj (U : Y.Opens))))) = 0) :
    I.ideal U = ⊤ := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) 1 = 0 := by
    rw [map_one]
    exact h1
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom] at happ
  have h2 := congrArg (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) happ
  have h4 : (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) 0 = 0 := map_zero _
  have h5 := CommRingCat.hom_inv_apply (I.subschemeObjIso U)
      ((Ideal.Quotient.mk (I.ideal U)) (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))))
  have h3 : (Ideal.Quotient.mk (I.ideal U))
      (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))) = 0 :=
    h5.symm.trans (h2.trans h4)
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h3)

theorem coordinate_center_containment {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (h_mem_1333 : H ≤ Z) (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (x : X) (hxU : x ∈ U) (h_loc_21712 : x ∈ Z.support) : a ∈ S := by
  by_contra ha
  obtain ⟨i, hi⟩ := exists_complement_index m S ha
  have h_loc_24450 := c.ideal_eq_span_coordinates hU H {a} hH
  have h_mem_1577 : c.exists_geometric_bound_of_generators a ∈ H.ideal ⟨U, hU⟩ := by
    rw [h_loc_24450]
    refine Ideal.subset_span ⟨a, ?_, rfl⟩
    simp
  have hmem : c.exists_geometric_bound_of_generators a ∈ Z.ideal ⟨U, hU⟩ := h_mem_1333 ⟨U, hU⟩ h_mem_1577
  have hV : IsAffineOpen ((Opens.map Z.subschemeι.base).obj U) :=
    affine_preimage_subscheme Z hU
  have h_loc_18213 : (c.restrict_etale_chart hU Z S int_109).exists_geometric_bound_of_generators i = 0 := by
    rw [EtaleCoordinateChart.restricted_chart_coordinate, hi]
    exact restrict_subscheme_section_eq_zero Z ⟨U, hU⟩ _ _ hmem
  have hnz := coordinate_mem_non_zero_divisors hV (c.restrict_etale_chart hU Z S int_109) i
  have h1 := (mem_nonZeroDivisors_iff.mp hnz).1 1 (by rw [h_loc_18213, zero_mul])
  have htop : Z.ideal ⟨U, hU⟩ = ⊤ := ideal_eq_top_of_one_eq_zero Z ⟨U, hU⟩ h1
  exact not_mem_support_of_restrict_eq_top Z U x hxU
    ((Scheme.IdealSheafData.comap_open_top_iff Z hU).mpr htop) h_loc_21712

private theorem exists_transform_lift {X X₁ S : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData)
    (exists_det_difference_representation : j.ker = H) :
    ∃ q : (transform_ideal_sheaf π Z H).subscheme ⟶ S,
      q ≫ j = (transform_ideal_sheaf π Z H).subschemeι ≫ π := by
  subst exists_det_difference_representation
  exact exists_transform_lift_1 j π Z

theorem exists_transform_subscheme_map {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    ∃ q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme,
      q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π :=
  exists_transform_lift π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H)

def transform_subscheme_morphism {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme :=
  (exists_transform_subscheme_map π Z H).choose

theorem transform_map_comp_subscheme {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    transform_subscheme_morphism π Z H ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π :=
  (exists_transform_subscheme_map π Z H).choose_spec

private theorem transform_lift_condition {X X₁ S : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData) (exists_det_difference_representation : j.ker = H)
    (hπ : ideal_morphism_condition π Z) (q : (transform_ideal_sheaf π Z H).subscheme ⟶ S)
    (hq : q ≫ j = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    ideal_morphism_condition q (Z.comap j) := by
  subst exists_det_difference_representation
  have h2 : q ≫ j = transformed_subscheme_morphism j π Z ≫ j := by
    rw [hq, strict_transform_inclusion_square]
  have hlo_172 : q = transformed_subscheme_morphism j π Z := (cancel_mono j).mp h2
  rw [hlo_172]
  exact ideal_morphism_base_change j π Z hπ

theorem transform_subscheme_condition {X X₁ : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z H : X.IdealSheafData) (hπ : ideal_morphism_condition π Z) :
    ideal_morphism_condition (transform_subscheme_morphism π Z H) (Z.comap H.subschemeι) :=
  transform_lift_condition π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H) hπ
    (transform_subscheme_morphism π Z H) (transform_map_comp_subscheme π Z H)

theorem exists_subscheme_iso_of_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A = B) :
    ∃ e : A.subscheme ≅ B.subscheme, e.hom ≫ B.subschemeι = A.subschemeι := by
  subst h
  exact ⟨Iso.refl _, by rw [Iso.refl_hom, Category.id_comp]⟩

private theorem subscheme_point_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : I.subscheme) : I.subschemeι.base x ∈ (I.support : Set X) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self x

private theorem coordinate_stratum_ideal_congr {X : Scheme.{u}} {k : Type u} [Field k]
    {p₁ p₂ : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c₁ : EtaleCoordinateChart p₁ U m) (c₂ : EtaleCoordinateChart p₂ U m) (h : c₁.map = c₂.map) (T : Finset (Fin m)) :
    c₁.coordinate_stratum_ideal_1 T = c₂.coordinate_stratum_ideal_1 T := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  exact congrArg (fun f => (coordinate_ideal_sheaf k m T).comap f) h

private theorem boundary_member_at_center {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (D : X.IdealSheafData) (hD : D ∈ E) (y : X)
    (hy : y ∈ Z.support) :
    ∃ (U : X.Opens) (_ : y ∈ U) (_ : IsAffineOpen U) (m : ℕ) (c : EtaleCoordinateChart p U m)
      (S : Finset (Fin m)) (_ : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S),
      restrict_ideal_sheaf H U = ⊤ ∨ ∃ a : Fin m, restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a} ∧
        (restrict_ideal_sheaf D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {b}) := by
  obtain ⟨U, hyU, m, c, measure_estimate_of_continuous_graph, S, hinj, hnone, hsome, int_109⟩ := h_loc_23664 y hy
  obtain ⟨i, hi, h_loc_24041⟩ : ∃ (i : ℕ) (h : i < E.length), E[i] = D := List.mem_iff_getElem.mp hD
  have h_loc_6654 : 0 < (H :: E).length := by rw [List.length_cons]; omega
  have h_lt_1157 : i + 1 < (H :: E).length := by rw [List.length_cons]; omega
  have h_ne_zero_173 : ∀ t : Fin m, measure_estimate_of_continuous_graph 0 = some t → restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {t} := by
    intro t ht
    have h := hsome 0 h_loc_6654 t ht
    rw [List.getElem_cons_zero] at h
    exact h
  have h_le_6175 : measure_estimate_of_continuous_graph 0 = none → restrict_ideal_sheaf H U = ⊤ := by
    intro ht
    have h := hnone 0 h_loc_6654 ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hD0 : ∀ t : Fin m, measure_estimate_of_continuous_graph (i + 1) = some t → restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {t} := by
    intro t ht
    have h := hsome (i + 1) h_lt_1157 t ht
    simp only [List.getElem_cons_succ] at h
    rw [h_loc_24041] at h
    exact h
  have h_exists_127 : measure_estimate_of_continuous_graph (i + 1) = none → restrict_ideal_sheaf D U = ⊤ := by
    intro ht
    have h := hnone (i + 1) h_lt_1157 ht
    simp only [List.getElem_cons_succ] at h
    rw [h_loc_24041] at h
    exact h
  obtain ⟨V, h_loc_11180, hyV, h_loc_13353⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyU
  refine ⟨V, hyV, h_loc_11180, m, c.exists_algebraically_closed_lift h_loc_13353, S,
    restrict_coordinate_ideal h_loc_13353 c Z S int_109, ?_⟩
  cases h0 : measure_estimate_of_continuous_graph 0 with
  | none => exact Or.inl (restrict_eq_top_of_le H h_loc_13353 (h_le_6175 h0))
  | some t =>
      refine Or.inr ⟨t, restrict_coordinate_ideal h_loc_13353 c H {t} (h_ne_zero_173 t h0), ?_⟩
      cases h1 : measure_estimate_of_continuous_graph (i + 1) with
      | none => exact Or.inl (restrict_eq_top_of_le D h_loc_13353 (h_exists_127 h1))
      | some t' =>
          refine Or.inr ⟨t', ?_, restrict_coordinate_ideal h_loc_13353 c D {t'} (hD0 t' h1)⟩
          intro h_loc_16547
          subst h_loc_16547
          have hz := hinj 0 h_loc_6654 (i + 1) h_lt_1157 t' h0 h1
          omega

private theorem coordinate_center_restriction {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X)
    (Z H : X.IdealSheafData) (hπ : ideal_morphism_condition π Z)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) {S : Finset (Fin m)}
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (h_loc_22136 : restrict_ideal_sheaf H U = ⊤)
    (x : (transform_ideal_sheaf π Z H).subscheme)
    (hxU : (transform_ideal_sheaf π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) : False := by
  obtain ⟨s, hs, hmem⟩ := ideal_morphism_restrict π c S hπ int_109
    ((transform_ideal_sheaf π Z H).subschemeι.base x) hxU
  have htop : restrict_ideal_sheaf (transform_ideal_sheaf π Z H)
      (blowup_chart_data π c S hπ int_109 s hs).domain = ⊤ :=
    (blowup_chart_data π c S hπ int_109 s hs).transform_restrict_eq_top Z H h_loc_22136
  exact not_mem_support_of_restrict_eq_top (transform_ideal_sheaf π Z H)
    (blowup_chart_data π c S hπ int_109 s hs).domain
    ((transform_ideal_sheaf π Z H).subschemeι.base x) hmem htop
    (subscheme_point_mem_support (transform_ideal_sheaf π Z H) x)

private theorem transform_lift_comap_at {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (x : (transform_ideal_sheaf π Z H).subscheme)
    (hx : π.base ((transform_ideal_sheaf π Z H).subschemeι.base x) ∉ Z.support) :
    ∃ W : (transform_ideal_sheaf π Z H).subscheme.Opens, x ∈ W ∧
      restrict_ideal_sheaf ((transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι) W =
        restrict_ideal_sheaf (transform_ideal_sheaf q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (transform_ideal_sheaf π Z H).subscheme :=
    locally_noetherian_subscheme_1 _
  have := quasi_compact_ideal_inclusion π Z D
  have := quasi_compact_ideal_inclusion q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have h_loc_2842 : (Z.comap H.subschemeι).comap q
      = (Z.comap π).comap (transform_ideal_sheaf π Z H).subschemeι := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
  have h_loc_14041 : ∀ z : X₁, z ∈ (π ⁻¹ᵁ Z.support.compl) → π.base z ∉ Z.support := fun z hz => hz
  have h_loc_281 : ∀ z : (transform_ideal_sheaf π Z H).subscheme,
      z ∈ ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) →
        q.base z ∉ (Z.comap H.subschemeι).support := by
    intro z hz hmem
    have h1 : z ∈ ((Z.comap H.subschemeι).comap q).support := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [h_loc_2842, AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    have h2 : (transform_ideal_sheaf π Z H).subschemeι.base z ∈ (Z.comap π).support := h1
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h2
    have h3 : π.base ((transform_ideal_sheaf π Z H).subschemeι.base z) ∈ Z.support := h2
    have hz' : π.base ((transform_ideal_sheaf π Z H).subschemeι.base z) ∉ Z.support := hz
    exact hz' h3
  refine ⟨(transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl), hx, ?_⟩
  rw [restrict_comap_1 (transform_ideal_sheaf π Z H).subschemeι
      (transform_ideal_sheaf π Z D) (π ⁻¹ᵁ Z.support.compl)
      ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    transform_away_from_center π Z D _ h_loc_14041,
    ← restrict_comap_1 (transform_ideal_sheaf π Z H).subschemeι
      (D.comap π) (π ⁻¹ᵁ Z.support.compl)
      ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    transform_away_from_center q (Z.comap H.subschemeι)
      (D.comap H.subschemeι) _ h_loc_281,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]

private theorem pullback_chart_affine {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} [IsLocallyNoetherian X₁]
    {U : X.Opens} {m : ℕ} {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : PullbackChart π c S s) (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain)
    (Z H : X.IdealSheafData) (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (a : Fin m) (ha : a ∈ S) (is_unit_of_invertible_change : a ≠ s) (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (D : X.IdealSheafData)
    (h_le_2598 : restrict_ideal_sheaf D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {b})
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    restrict_ideal_sheaf ((transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι)
        ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) =
      restrict_ideal_sheaf (transform_ideal_sheaf q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) := by
  have : IsLocallyNoetherian (transform_ideal_sheaf π Z H).subscheme :=
    locally_noetherian_subscheme_1 _
  have := quasi_compact_ideal_inclusion π Z D
  have := quasi_compact_ideal_inclusion π Z H
  have := quasi_compact_ideal_inclusion q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hsa : s ∉ ({a} : Finset (Fin m)) := by
    simp only [Finset.mem_singleton]
    exact fun h => is_unit_of_invertible_change h.symm
  obtain ⟨s', hs'⟩ := exists_complement_index m ({a} : Finset (Fin m)) hsa
  have h_mem_2214 : s' ∈ erase_coordinate_indices m S a := mem_complement_indices m S a hs hs'
  have hZ' : restrict_ideal_sheaf (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
      = (c.restrict_etale_chart hU H {a} hH).coordinate_stratum_ideal_1 (erase_coordinate_indices m S a) :=
    restrict_stratum_to_hypersurface c hU Z H S a int_109 hH
  have hFa : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain = B.exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {a} :=
    B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH
  have h_loc_19004 : (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s' hs' q hq).exists_chart_for_parameter_fiber.map
      = (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a} hFa).map :=
    B.chart_transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s' hs' q hq
  rcases h_le_2598 with h_loc_309 | ⟨b, hba, h_loc_20842⟩
  · have hL : restrict_ideal_sheaf ((transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι)
        ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ :=
      restrict_comap_top_of_restrict_top (transform_ideal_sheaf π Z H) B.domain
        (transform_ideal_sheaf π Z D) (B.transform_restrict_eq_top Z D h_loc_309)
    have hR : restrict_ideal_sheaf (transform_ideal_sheaf q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
      have h := (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s'
          hs' q hq).transform_restrict_eq_top (Z.comap H.subschemeι)
          (D.comap H.subschemeι) (restrict_comap_top_of_restrict_top H U D h_loc_309)
      exact h
    rw [hL, hR]
  · have hb : b ∉ ({a} : Finset (Fin m)) := by
      simp only [Finset.mem_singleton]
      exact hba
    obtain ⟨b', hb'⟩ := exists_complement_index m ({a} : Finset (Fin m)) hb
    have h_loc_13785 : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {complement_order_embedding m {a} b'} := by
      rw [hb']
      exact h_loc_20842
    have h_loc_13804 : restrict_ideal_sheaf (D.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
        = (c.restrict_etale_chart hU H {a} hH).coordinate_stratum_ideal_1 {b'} :=
      EtaleCoordinateChart.restrict_coordinate_to_stratum c hU H {a} hH b' D h_loc_13785
    have hiff : (b = s) ↔ (b' = s') := by
      constructor
      · intro h
        apply (complement_order_embedding m ({a} : Finset (Fin m))).injective
        rw [hb', hs', h]
      · intro h
        rw [← hb', ← hs', h]
    by_cases hbs : b = s
    · have hL : restrict_ideal_sheaf ((transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι)
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        refine restrict_comap_top_of_restrict_top (transform_ideal_sheaf π Z H) B.domain
          (transform_ideal_sheaf π Z D) ?_
        rw [B.transform_coordinate_ideal_on_chart Z D hs int_109 b h_loc_20842, if_pos hbs]
      have hR : restrict_ideal_sheaf (transform_ideal_sheaf q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        have h := (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s'
            hs' q hq).transform_coordinate_ideal_on_chart (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_mem_2214 hZ' b' h_loc_13804
        rw [if_pos (hiff.mp hbs)] at h
        exact h
      rw [hL, hR]
    · have hL : restrict_ideal_sheaf ((transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι)
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a} hFa).coordinate_stratum_ideal_1 {b'} := by
        refine EtaleCoordinateChart.restrict_coordinate_to_stratum B.exists_chart_for_parameter_fiber hB
          (transform_ideal_sheaf π Z H) {a} hFa b' (transform_ideal_sheaf π Z D) ?_
        rw [B.transform_coordinate_ideal_on_chart Z D hs int_109 b h_loc_20842, if_neg hbs, hb']
      have hR : restrict_ideal_sheaf (transform_ideal_sheaf q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s'
              hs' q hq).exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {b'} := by
        have h := (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s'
            hs' q hq).transform_coordinate_ideal_on_chart (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_mem_2214 hZ' b' h_loc_13804
        rw [if_neg (fun hxx => hbs (hiff.mpr hxx))] at h
        exact h
      rw [hL, hR]
      exact coordinate_stratum_ideal_congr
        (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a} hFa)
        (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s' hs' q hq).exists_chart_for_parameter_fiber
        h_loc_19004.symm {b'}

private theorem transform_lift_comap {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (hπ : ideal_morphism_condition π Z)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ} (c : EtaleCoordinateChart p U m)
    {S : Finset (Fin m)} (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) {a : Fin m} (ha : a ∈ S)
    (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (h_le_2598 : restrict_ideal_sheaf D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {b})
    (x : (transform_ideal_sheaf π Z H).subscheme)
    (hxU : (transform_ideal_sheaf π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) :
    ∃ W : (transform_ideal_sheaf π Z H).subscheme.Opens, x ∈ W ∧
      restrict_ideal_sheaf ((transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι) W =
        restrict_ideal_sheaf (transform_ideal_sheaf q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (transform_ideal_sheaf π Z H).subscheme :=
    locally_noetherian_subscheme_1 _
  have := quasi_compact_ideal_inclusion π Z H
  obtain ⟨s, hs, hmem⟩ := ideal_morphism_restrict π c S hπ int_109
    ((transform_ideal_sheaf π Z H).subschemeι.base x) hxU
  have is_unit_of_invertible_change : a ≠ s := by
    intro h_arg_4320
    have h_le_7456 : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {s} := by rw [hH, h_arg_4320]
    have hbot := (blowup_chart_data π c S hπ int_109 s hs).strict_transform_preimage_eq_bot
      Z H hs int_109 h_le_7456
    have hx0 : x ∈ (transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ
        (blowup_chart_data π c S hπ int_109 s hs).domain := hmem
    rw [hbot] at hx0
    exact hx0
  obtain ⟨V, h_loc_13353, h_loc_11180, hxV⟩ :=
    (blowup_chart_data π c S hπ int_109 s hs).exists_affine_chart_neighborhood
      ((transform_ideal_sheaf π Z H).subschemeι.base x) hmem
  refine ⟨(transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  exact pullback_chart_affine ((blowup_chart_data π c S hπ int_109 s hs).exi_100 V h_loc_13353)
    hU h_loc_11180 Z H hs int_109 a ha is_unit_of_invertible_change hH D h_le_2598 q hq

theorem boundary_transform_of_le {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι =
      transform_ideal_sheaf q (Z.comap H.subschemeι) (D.comap H.subschemeι) := by
  refine ideal_eq_of_locally_eq _ _ (fun x => ?_)
  by_cases hx : π.base ((transform_ideal_sheaf π Z H).subschemeι.base x) ∈ Z.support
  · obtain ⟨U, hyU, hU, m, c, S, hZc, h_mem_2233⟩ :=
      boundary_member_at_center p Z H E h_loc_23664 D hD
        (π.base ((transform_ideal_sheaf π Z H).subschemeι.base x)) hx
    rcases h_mem_2233 with h_loc_22136 | ⟨a, hH, h_le_2598⟩
    · exact (coordinate_center_restriction π Z H hπ c hZc h_loc_22136 x hyU).elim
    · exact transform_lift_comap π Z H hπ q hq D hU c hZc
        (coordinate_center_containment hU c Z H S a h_mem_1333 hH hZc
          (π.base ((transform_ideal_sheaf π Z H).subschemeι.base x)) hyU hx) hH h_le_2598 x hyU
  · exact transform_lift_comap_at π Z H q hq D x hx

theorem boundary_resolution_transform {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z (H :: E)) (h_mem_1333 : H ≤ Z) (hπ : ideal_morphism_condition π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (transform_ideal_sheaf π Z D).comap (transform_ideal_sheaf π Z H).subschemeι =
      transform_ideal_sheaf (transform_subscheme_morphism π Z H) (Z.comap H.subschemeι) (D.comap H.subschemeι) :=
  boundary_transform_of_le p π Z H E h_loc_23664 h_mem_1333 hπ
    (transform_subscheme_morphism π Z H) (transform_map_comp_subscheme π Z H) D hD

end SchemeGeometry_7

end
