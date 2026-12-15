import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.PullbackChartCoordinateDivisor_M58397
import R.CoordinateHyperplaneIdeal_M00076
import R.BlowupChartCoordinateApply_M68617
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def erase_coordinate_indices (m : ℕ) (S : Finset (Fin m)) (a : Fin m) :
    Finset (Fin (m - ({a} : Finset (Fin m)).card)) :=
  Finset.filter (fun i => complement_order_embedding m {a} i ∈ S) Finset.univ

theorem mem_complement_indices_iff (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    (i : Fin (m - ({a} : Finset (Fin m)).card)) :
    i ∈ erase_coordinate_indices m S a ↔ complement_order_embedding m {a} i ∈ S := by
  simp [erase_coordinate_indices]

theorem mem_complement_indices (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    {s : Fin m} (hs : s ∈ S) {i : Fin (m - ({a} : Finset (Fin m)).card)}
    (hi : complement_order_embedding m {a} i = s) : i ∈ erase_coordinate_indices m S a := by
  rw [mem_complement_indices_iff, hi]
  exact hs

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem restriction_eq_chart_comp (B : PullbackChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) :
    (B.exists_chart_for_parameter_fiber.exists_algebraically_closed_lift hV).map ≫ affine_chart_endomorphism_1 k m S s =
      π.resLE U V (hV.trans B.domain_le_preimage) ≫ c.map := by
  have key : X₁.homOfLE hV ≫ π.resLE U B.domain B.domain_le_preimage
      = π.resLE U V (hV.trans B.domain_le_preimage) := by
    apply (cancel_mono (Scheme.Opens.ι U)).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
      Scheme.Hom.resLE_comp_ι]
  rw [EtaleCoordinateChart.restrict_scalars_map_matrix, Category.assoc, B.comm, ← Category.assoc, key]

def PullbackChart.exi_100 (B : PullbackChart π c S s) (V : X₁.Opens) (hV : V ≤ B.domain) :
    PullbackChart π c S s where
  domain := V
  domain_le_preimage := hV.trans B.domain_le_preimage
  exists_chart_for_parameter_fiber := B.exists_chart_for_parameter_fiber.exists_algebraically_closed_lift hV
  comm := restriction_eq_chart_comp B V hV

@[simp] theorem PullbackChart.refined_chart_domain (B : PullbackChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.exi_100 V hV).domain = V := rfl

theorem PullbackChart.parameter_chart_lift_eq (B : PullbackChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.exi_100 V hV).exists_chart_for_parameter_fiber = B.exists_chart_for_parameter_fiber.exists_algebraically_closed_lift hV := rfl

theorem PullbackChart.exists_affine_chart_neighborhood (B : PullbackChart π c S s) (x : X₁)
    (hx : x ∈ B.domain) :
    ∃ V : X₁.Opens, V ≤ B.domain ∧ IsAffineOpen V ∧ x ∈ V := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X₁.isBasis_affineOpens hx
  exact ⟨V, hVU, hV, hxV⟩

private theorem open_inclusion_app_top {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).ge = V.topIso.inv := by
  simp
  rfl

private theorem stratum_ideal_top {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} [IsAffine V.toScheme]
    (d : EtaleCoordinateChart p' V n) (T : Finset (Fin n)) :
    (d.coordinate_stratum_ideal_1 T).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
      Ideal.map V.topIso.inv.hom (Ideal.span (d.exists_geometric_bound_of_generators '' (T : Set (Fin n)))) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, Scheme.IdealSheafData.comap_ideal_top_affine,
    affine_coordinate_span, Scheme.IdealSheafData.ideal_of_top_sections, Ideal.map_span,
    Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem restrict_ideal_top_1 {Y : Scheme.{u}} (J : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) [IsAffine V.toScheme] :
    (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩
      = Ideal.map V.topIso.inv.hom (J.ideal ⟨V, hV⟩) := by
  rw [← open_inclusion_app_top V]
  exact Scheme.IdealSheafData.comap_ideal_affine J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (Scheme.Opens.ι_preimage_self V).ge

private theorem chart_pullback_coordinate {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (d : EtaleCoordinateChart p' V n)
    (j : Fin n) :
    (Scheme.Hom.appTop d.map).hom (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j))
      = V.topIso.inv.hom (d.exists_geometric_bound_of_generators j) := by
  rw [EtaleCoordinateChart.chart_coordinate_eq_pullback]
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem app_le_top_top {A B : Scheme.{u}} (f : A ⟶ B)
    (e : (⊤ : A.Opens) ≤ f ⁻¹ᵁ (⊤ : B.Opens)) :
    f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e = Scheme.Hom.appTop f := by
  have h1 : A.presheaf.map (homOfLE e).op = 𝟙 Γ(A, ⊤) := A.presheaf.map_id (op (⊤ : A.Opens))
  calc f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e
      = f.app (⊤ : B.Opens) ≫ A.presheaf.map (homOfLE e).op := rfl
    _ = f.app (⊤ : B.Opens) ≫ 𝟙 Γ(A, ⊤) := by rw [h1]
    _ = Scheme.Hom.appTop f := Category.comp_id _

theorem restrict_stratum_to_hypersurface (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a}) :
    restrict_ideal_sheaf (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U) =
      (c.restrict_etale_chart hU H {a} hH).coordinate_stratum_ideal_1 (erase_coordinate_indices m S a) := by
  classical
  have hW : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_preimage_subscheme H hU
  have : IsAffine (H.subschemeι ⁻¹ᵁ U).toScheme := hW
  have hmem : c.exists_geometric_bound_of_generators a ∈ H.ideal ⟨U, hU⟩ := by
    rw [c.ideal_eq_span_coordinates hU H {a} hH]
    exact Ideal.subset_span ⟨a, by simp, rfl⟩
  have hφa : (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators a) = 0 := by
    have happ := Scheme.IdealSheafData.subschemeι_app H ⟨U, hU⟩
    have com_102 := congrArg (fun f => (CommRingCat.Hom.hom f) (c.exists_geometric_bound_of_generators a)) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at com_102
    rw [Scheme.Hom.appLE_eq_app, com_102,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hlo_136 : Ideal.span
        ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))))
      = Ideal.span ((c.restrict_etale_chart hU H {a} hH).exists_geometric_bound_of_generators ''
          ((erase_coordinate_indices m S a : Finset (Fin (m - ({a} : Finset (Fin m)).card))) :
            Set (Fin (m - ({a} : Finset (Fin m)).card)))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      by_cases h_ne_28 : j = a
      · subst h_ne_28
        rw [hφa]
        exact Ideal.zero_mem _
      · have h_loc_19089 : j ∉ ({a} : Finset (Fin m)) := by simpa using h_ne_28
        obtain ⟨i, hi⟩ := exists_complement_index m ({a} : Finset        (Fin m)) h_loc_19089
        have h_mem_2404 : i ∈ erase_coordinate_indices m S a :=
          mem_complement_indices m S a (Finset.mem_coe.mp               hj) hi
        refine Ideal.subset_span ⟨i, Finset.mem_coe.mpr  h_mem_2404, ?_⟩
        rw [c.restricted_chart_coordinate hU H {a} hH i,                     hi]
    · rw [Ideal.span_le]
      rintro x ⟨i, hi, rfl⟩
      rw [c.restricted_chart_coordinate hU H {a} hH i]
      exact Ideal.subset_span ⟨c.exists_geometric_bound_of_generators (complement_order_embedding m {a} i),
        ⟨complement_order_embedding m {a} i, Finset.mem_coe.mpr ((mem_complement_indices_iff m S a i).mp
          (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩
  have h_loc_13933 : (restrict_ideal_sheaf (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩
      = ((c.restrict_etale_chart hU H {a} hH).coordinate_stratum_ideal_1 (erase_coordinate_indices m S a)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩ := by
    rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_top_1 (Z.comap H.subschemeι) hW,
      stratum_ideal_top,
      Scheme.IdealSheafData.comap_ideal_affine Z H.subschemeι ⟨U, hU⟩
        ⟨H.subschemeι ⁻¹ᵁ U, hW⟩ le_rfl,
      c.ideal_eq_span_coordinates hU Z S int_109, Ideal.map_span, hlo_136]
  exact (Scheme.IdealSheafData.equivOfIsAffine
    (X := (H.subschemeι ⁻¹ᵁ U).toScheme)).injective h_loc_13933

private theorem transform_chart_preimage_le (B : PullbackChart π c S s)
    (Z H : X.IdealSheafData)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    (transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain ≤ q ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) := by
  intro y hy
  have h2 : ((transform_ideal_sheaf π Z H).subschemeι ≫ π).base y ∈ U := B.domain_le_preimage hy
  rw [← hq] at h2
  exact h2

private theorem transform_coordinate_hyperplane (B : PullbackChart π c S s)
    (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (a : Fin m) (ha : a ∈ S) (is_unit_of_invertible_change : a ≠ s) (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a}
        (B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH)).map ≫
          structure_morphism k (m - ({a} : Finset (Fin m)).card) =
      ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ (q ≫ (H.subschemeι ≫ p)) := by
  have h := (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a}
    (B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH)).scheme_relation
  rw [h, ← Category.assoc (transform_ideal_sheaf π Z H).subschemeι π p, ← hq, Category.assoc]

private theorem chart_transform_of_distinct_indices (B : PullbackChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (a : Fin m) (ha : a ∈ S) (is_unit_of_invertible_change : a ≠ s) (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complement_order_embedding m {a} s' = s)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a}
        (B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH)).map ≫
          affine_chart_endomorphism_1 k (m - ({a} : Finset (Fin m)).card) (erase_coordinate_indices m S a) s' =
      q.resLE (H.subschemeι ⁻¹ᵁ U) ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain)
          (transform_chart_preimage_le B Z H q hq) ≫
        (c.restrict_etale_chart hU H {a} hH).map := by
  classical
  have hle := transform_chart_preimage_le B Z H q hq
  have hr : q.resLE (H.subschemeι ⁻¹ᵁ U)
        ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle ≫ (H.subschemeι ⁻¹ᵁ U).ι
      = ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ q := by
    rw [Scheme.Hom.resLE_comp_ι]
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, chart_endomorphism_over_base,
      transform_coordinate_hyperplane B hB Z H hs int_109 a ha is_unit_of_invertible_change hH q hq,
      (c.restrict_etale_chart hU H {a} hH).scheme_relation]
    simp only [← Category.assoc]
    rw [hr]
  · rintro ⟨i₀⟩
    have hL : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a}
            (B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH)).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
              (((transform_ideal_sheaf π Z H).subschemeι.appLE B.domain
                ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
                (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators (complement_order_embedding m {a} j))) := by
      intro j
      rw [chart_pullback_coordinate, EtaleCoordinateChart.restricted_chart_coordinate]
    have hM : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (c.restrict_etale_chart hU H {a} hH).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = (H.subschemeι ⁻¹ᵁ U).topIso.inv.hom
              ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
                (c.exists_geometric_bound_of_generators (complement_order_embedding m {a} j))) := by
      intro j
      rw [chart_pullback_coordinate, EtaleCoordinateChart.restricted_chart_coordinate]
    have hlo_102 : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl
          ≫ q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle
        = π.appLE U B.domain B.domain_le_preimage
          ≫ (transform_ideal_sheaf π Z H).subschemeι.appLE B.domain
              ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE q H.subschemeι U (H.subschemeι ⁻¹ᵁ U)
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl hle,
        Scheme.Hom.appLE_comp_appLE (transform_ideal_sheaf π Z H).subschemeι π U B.domain
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) B.domain_le_preimage le_rfl]
      exact Scheme.Hom.app_le_congr_1 hq _ _ _ _
    have h_loc_19993 : ∀ x : Γ(X, U),
        (q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom x)
        = ((transform_ideal_sheaf π Z H).subschemeι.appLE B.domain
            ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
          ((π.appLE U B.domain B.domain_le_preimage).hom x) := by
      intro x
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) x) hlo_102
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have e2 : (⊤ : ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain).toScheme.Opens)
        ≤ (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
            ⁻¹ᵁ (⊤ : (H.subschemeι ⁻¹ᵁ U).toScheme.Opens) := by simp
    have hres : (H.subschemeι ⁻¹ᵁ U).topIso.inv ≫
          Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
        = q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle
          ≫ ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv := by
      rw [← open_inclusion_app_top (H.subschemeι ⁻¹ᵁ U),
        ← app_le_top_top (q.resLE (H.subschemeι ⁻¹ᵁ U)
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle) e2,
        Scheme.Hom.appLE_comp_appLE (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
          (H.subschemeι ⁻¹ᵁ U).ι (H.subschemeι ⁻¹ᵁ U) ⊤ ⊤ (Scheme.Opens.ι_preimage_self _).ge e2,
        ← open_inclusion_app_top
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain),
        Scheme.Hom.appLE_comp_appLE
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain).ι q (H.subschemeι ⁻¹ᵁ U)
          ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) ⊤ hle
          (Scheme.Opens.ι_preimage_self _).ge]
      exact Scheme.Hom.app_le_congr_1 hr _ _ _ _
    have h_loc_6437 : ∀ y : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U),
        (Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle)).hom
          ((H.subschemeι ⁻¹ᵁ U).topIso.inv.hom y)
        = ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
            ((q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom y) := by
      intro y
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) y) hres
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have h_exists_120 : (complement_order_embedding m {a} i₀ ∈ S ∧ complement_order_embedding m {a} i₀ ≠ s)
        ↔ (i₀ ∈ erase_coordinate_indices m S a ∧ i₀ ≠ s') := by
      rw [mem_complement_indices_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 (by rw [hh, hs'])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 ((complement_order_embedding m {a}).injective (by rw [hh, hs']))⟩
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [chart_pullback_coord, hM i₀, h_loc_6437, h_loc_19993,
      PullbackChart.fiber_generator_by_cases B (complement_order_embedding m {a} i₀)]
    by_cases hP : complement_order_embedding m {a} i₀ ∈ S ∧ complement_order_embedding m {a} i₀ ≠ s
    · rw [if_pos hP, if_pos (h_exists_120.mp hP)]
      simp only [map_mul]
      rw [hL i₀, hL s', hs']
    · rw [if_neg hP, if_neg (fun hh => hP (h_exists_120.mpr hh))]
      exact hL i₀

def PullbackChart.transform_coordinate (B : PullbackChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (a : Fin m) (ha : a ∈ S) (is_unit_of_invertible_change : a ≠ s) (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complement_order_embedding m {a} s' = s)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    PullbackChart q (c.restrict_etale_chart hU H {a} hH) (erase_coordinate_indices m S a) s' where
  domain := (transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain
  domain_le_preimage := transform_chart_preimage_le B Z H q hq
  exists_chart_for_parameter_fiber :=
    { map := (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a}
        (B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH)).map
      scheme_relation :=
        transform_coordinate_hyperplane B hB Z H hs int_109 a ha is_unit_of_invertible_change hH q hq
      scheme_compatibility_2 := (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a}
        (B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH)).scheme_compatibility_2 }
  comm :=
    chart_transform_of_distinct_indices B hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s' hs' q hq

@[simp] theorem PullbackChart.coordinate_stratum_chart_variable (B : PullbackChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (a : Fin m) (ha : a ∈ S) (is_unit_of_invertible_change : a ≠ s) (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complement_order_embedding m {a} s' = s)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s' hs' q hq).domain =
      (transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain := rfl

theorem PullbackChart.chart_transform_coordinate (B : PullbackChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (a : Fin m) (ha : a ∈ S) (is_unit_of_invertible_change : a ≠ s) (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complement_order_embedding m {a} s' = s)
    (q : (transform_ideal_sheaf π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (transform_ideal_sheaf π Z H).subschemeι ≫ π) :
    (B.transform_coordinate hU hB Z H hs int_109 a ha is_unit_of_invertible_change hH s' hs' q hq).exists_chart_for_parameter_fiber.map =
      (B.exists_chart_for_parameter_fiber.restrict_etale_chart hB (transform_ideal_sheaf π Z H) {a}
        (B.pullback_chart_coordinate_divisor Z H hs int_109 a ha is_unit_of_invertible_change hH)).map := rfl

theorem PullbackChart.strict_transform_preimage_eq_bot (B : PullbackChart π c S s)
    (Z H : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z H)]
    (hs : s ∈ S) (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {s}) :
    (transform_ideal_sheaf π Z H).subschemeι ⁻¹ᵁ B.domain = ⊥ := by
  have htop : restrict_ideal_sheaf (transform_ideal_sheaf π Z H) B.domain = ⊤ :=
    B.transform_pivot_ideal_eq_top Z H hs int_109 hH
  rw [eq_bot_iff]
  intro y hy
  have hxB : (transform_ideal_sheaf π Z H).subschemeι.base y ∈ B.domain := hy
  have h_mem_1123 : (transform_ideal_sheaf π Z H).subschemeι.base y ∈ (transform_ideal_sheaf π Z H).support := by
    have hr : (transform_ideal_sheaf π Z H).subschemeι.base y ∈
        Set.range (transform_ideal_sheaf π Z H).subschemeι.base := Set.mem_range_self y
    rwa [Scheme.IdealSheafData.range_subschemeι] at hr
  have h1 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((transform_ideal_sheaf π Z H).comap B.domain.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact h_mem_1123
  rw [← restrict_ideal_sheaf_eq_comap_1, htop, Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((⊥ : TopologicalSpace.Closeds ↥B.domain) : Set ↥B.domain) :=
    h1
  simp at h2

end SchemeGeometry_7

end
