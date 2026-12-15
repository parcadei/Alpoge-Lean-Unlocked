import Mathlib
import R.ExistsAlgebraicallyClosedLift_M27521
import R.IdealSheafConditionFlatComap_M77542
import R.CompAppTopApply_M30696
import R.CoordinateHyperplaneIdeal_M00076
import R.BlowupChartCoordinateApply_M68617
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

universe u

structure PullbackChart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)) (s : Fin m) where
  domain : X₁.Opens
  domain_le_preimage : domain ≤ π ⁻¹ᵁ U
  exists_chart_for_parameter_fiber : EtaleCoordinateChart (π ≫ p) domain m
  comm : exists_chart_for_parameter_fiber.map ≫ affine_chart_endomorphism_1 k m S s = π.resLE U domain domain_le_preimage ≫ c.map

private theorem exists_open_pullback {X₁ M : Scheme.{u}} (V : X₁.Opens)
    (q : V.toScheme ⟶ M) (W : M.Opens) :
    ∃ (dom : X₁.Opens) (h_arg_8931 : dom ≤ V) (g : dom.toScheme ⟶ W.toScheme)
      (r : dom.toScheme ⟶ V.toScheme),
      IsPullback g r W.ι q ∧ r ≫ V.ι = dom.ι ∧
        ∀ y, q.base y ∈ W → V.ι.base y ∈ dom := by
  classical
  have h_le_4336 : Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι) ≤ V := by
    rintro x ⟨y, rfl⟩
    have h1 : V.ι.base ((q ⁻¹ᵁ W).ι.base y) ∈ Set.range V.ι.base := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at h1
    exact h1
  obtain ⟨e, he⟩ : ∃ e : (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).toScheme ≅
      (q ⁻¹ᵁ W).toScheme,
      e.hom ≫ ((q ⁻¹ᵁ W).ι ≫ V.ι) = (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι :=
    ⟨IsOpenImmersion.isoOfRangeEq (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι
        ((q ⁻¹ᵁ W).ι ≫ V.ι) (Scheme.Opens.range_ι _),
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  refine ⟨Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι), h_le_4336, e.hom ≫ (q ∣_ W),
    e.hom ≫ (q ⁻¹ᵁ W).ι, ?_, ?_, ?_⟩
  · have h1 : IsPullback e.hom (e.hom ≫ (q ⁻¹ᵁ W).ι) ((q ⁻¹ᵁ W).ι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h2 := h1.paste_horiz (isPullback_morphismRestrict q W)
    rwa [Category.id_comp] at h2
  · rw [Category.assoc]
    exact he
  · intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩

private theorem restrict_center_eq_top {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)) (Z : X.IdealSheafData)
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    ∃ F : ∀ s : Fin m, s ∈ S → PullbackChart π c S s,
      (∀ (s : Fin m) (hs : s ∈ S),
          IsPullback (F s hs).exists_chart_for_parameter_fiber.map
            (π.resLE U (F s hs).domain (F s hs).domain_le_preimage)
            (affine_chart_endomorphism_1 k m S s) c.map) ∧
      (∀ x : ↥X₁, x ∈ π ⁻¹ᵁ U → ∃ (s : Fin m) (hs : s ∈ S), x ∈ (F s hs).domain) := by
  classical
  have : AlgebraicGeometry.Etale c.map := c.scheme_compatibility_2
  have : AlgebraicGeometry.Flat c.map := inferInstance
  have hcomap : Z.comap U.ι = (coordinate_ideal_sheaf k m S).comap c.map := by
    rw [← restrict_ideal_sheaf_eq_comap_1, int_109, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  have hres : ideal_morphism_condition (π ∣_ U) ((coordinate_ideal_sheaf k m S).comap c.map) := by
    have h1 := hπ.exists_algebraically_closed_lift U
    rwa [hcomap] at h1
  obtain ⟨q, -, hq⟩ := (coordinate_blowup_ideal_condition k m S).exists_pullback_of_ideal_condition c.map hres
  have key : ∀ (s : Fin m) (hs : s ∈ S), ∃ B : PullbackChart π c S s,
      IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map ∧
        ∀ y, q.base y ∈ Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs) →
          (π ⁻¹ᵁ U).ι.base y ∈ B.domain := by
    intro s hs
    obtain ⟨dom, hle, g, r, hpb, h_loc_18782, hmem⟩ :=
      exists_open_pullback (π ⁻¹ᵁ U) q (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs))
    have hrange : Set.range (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs)).ι.base
        = Set.range (affine_chart_inclusion k m S s hs).base :=
      Scheme.Opens.range_ι (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs))
    obtain ⟨hlo_145, h_le_6316⟩ : ∃ e : (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs)).toScheme ≅
        coordinate_space k m,
        e.hom ≫ affine_chart_endomorphism_1 k m S s =
          (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs)).ι ≫ coordinate_chart_morphism k m S := by
      refine ⟨IsOpenImmersion.isoOfRangeEq
          (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs)).ι
          (affine_chart_inclusion k m S s hs) hrange ≪≫ local_stage_eq_pullback k m S s hs, ?_⟩
      have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
        (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs)).ι
        (affine_chart_inclusion k m S s hs) hrange
      rw [Iso.trans_hom, Category.assoc, ← coordinate_blowup_chart_factor,
        ← Category.assoc, hfac]
    have h_loc_19781 : hlo_145.inv ≫ (Scheme.Hom.opensRange (affine_chart_inclusion k m S s hs)).ι ≫
        coordinate_chart_morphism k m S = affine_chart_endomorphism_1 k m S s := by
      rw [← h_le_6316, Iso.inv_hom_id_assoc]
    have hleft : r ≫ (π ∣_ U) = π.resLE U dom hle := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, h_loc_18782]
    have hsq : IsPullback (g ≫ hlo_145.hom) (π.resLE U dom hle) (affine_chart_endomorphism_1 k m S s) c.map := by
      have h1 : IsPullback (g ≫ hlo_145.hom) (𝟙 _) hlo_145.inv g :=
        IsPullback.of_vert_isIso ⟨by simp⟩
      have h2 := h1.paste_vert (hpb.paste_vert hq)
      rwa [Category.id_comp, hleft, h_loc_19781] at h2
    have h_loc_11860 : AlgebraicGeometry.Etale (g ≫ hlo_145.hom) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip c.scheme_compatibility_2
    refine ⟨⟨dom, hle, ⟨g ≫ hlo_145.hom, ?_, h_loc_11860⟩, hsq.w⟩, hsq, hmem⟩
    calc (g ≫ hlo_145.hom) ≫ structure_morphism k m
        = (g ≫ hlo_145.hom) ≫ affine_chart_endomorphism_1 k m S s ≫ structure_morphism k m := by
          rw [chart_endomorphism_over_base]
      _ = ((g ≫ hlo_145.hom) ≫ affine_chart_endomorphism_1 k m S s) ≫ structure_morphism k m := by
          simp only [Category.assoc]
      _ = (π.resLE U dom hle ≫ c.map) ≫ structure_morphism k m := by rw [hsq.w]
      _ = π.resLE U dom hle ≫ c.map ≫ structure_morphism k m := by simp only [Category.assoc]
      _ = π.resLE U dom hle ≫ U.ι ≫ p := by rw [c.scheme_relation]
      _ = (π.resLE U dom hle ≫ U.ι) ≫ p := by simp only [Category.assoc]
      _ = (dom.ι ≫ π) ≫ p := by rw [Scheme.Hom.resLE_comp_ι]
      _ = dom.ι ≫ π ≫ p := by simp only [Category.assoc]
  choose F dimension_eq dimension_eq_1 using key
  refine ⟨F, dimension_eq, ?_⟩
  intro x hx
  have hx' : x ∈ Set.range (π ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  have hy : q.base y ∈
      (⨆ i : ↥S, Scheme.Hom.opensRange (affine_chart_inclusion k m S i.1 i.2)) := by
    rw [coordinate_charts_cover k m S]
    simp
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i.1, i.2, dimension_eq_1 i.1 i.2 y hi⟩

def blowup_chart_data {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (s : Fin m) (hs : s ∈ S) : PullbackChart π c S s :=
  (restrict_center_eq_top π c S Z hπ int_109).choose s hs

theorem ideal_morphism_restrict_1 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (s : Fin m) (hs : s ∈ S) :
    IsPullback (blowup_chart_data π c S hπ int_109 s hs).exists_chart_for_parameter_fiber.map
      (π.resLE U (blowup_chart_data π c S hπ int_109 s hs).domain
        (blowup_chart_data π c S hπ int_109 s hs).domain_le_preimage)
      (affine_chart_endomorphism_1 k m S s) c.map :=
  (restrict_center_eq_top π c S Z hπ int_109).choose_spec.1 s hs

theorem ideal_morphism_restrict {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : ideal_morphism_condition π Z) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ U) :
    ∃ (s : Fin m) (hs : s ∈ S), x ∈ (blowup_chart_data π c S hπ int_109 s hs).domain :=
  (restrict_center_eq_top π c S Z hπ int_109).choose_spec.2 x hx

theorem PullbackChart.pullback_chart_affine_comparison {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : PullbackChart π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    IsAffine B.domain.toScheme := by
  have : IsAffine (coordinate_space k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (affine_coordinate_space k m).hom
  exact AlgebraicGeometry.IsAffine.of_isPullback hB

theorem PullbackChart.pullback_chart_coordinate_comparison {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : PullbackChart π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.exists_chart_for_parameter_fiber.map (π.resLE U B.domain B.domain_le_preimage) (affine_chart_endomorphism_1 k m S s) c.map) :
    IsPushout (Scheme.Hom.appTop (affine_chart_endomorphism_1 k m S s)) (Scheme.Hom.appTop c.map)
      (Scheme.Hom.appTop B.exists_chart_for_parameter_fiber.map)
      (Scheme.Hom.appTop (π.resLE U B.domain B.domain_le_preimage)) := by
  have : IsAffine (coordinate_space k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (affine_coordinate_space k m).hom
  exact AlgebraicGeometry.isPushout_appTop_of_isPullback hB

end SchemeGeometry_7

end
