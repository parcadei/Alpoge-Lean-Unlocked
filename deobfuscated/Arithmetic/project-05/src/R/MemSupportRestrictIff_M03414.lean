import Mathlib
import R.IrreducibleComponentNotSubsetSupport_M07676
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.PullbackChartCoordinateDivisor_M58397
import R.BlowupChartCoordinateApply_M68617
import R.NotMemSupportOfRestrictEqTop_M78761
import R.TransformBoundaryLength_M82921
import R.RestrictCoordinateIdeal_M86799
import R.AppTopCompApply_M67315
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapEqPreimage_M12810
import R.StableUnderBaseChangedEndomorphism_M91027
import R.LocalIdealPresentation_M19502
import R.BoundaryIntersectionBounds_M42939
import R.CubicSplittingHeightTransfer_M17238
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem mem_support_restrict_iff {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∈ (restrict_ideal_sheaf K V).support ↔ V.ι v ∈ K.support := by
  rw [restrict_ideal_sheaf_eq_comap_1]
  have h : (↑(K.comap V.ι).support : Set ↥V.toScheme) = ⇑V.ι ⁻¹' (↑K.support : Set ↥Y) :=
    support_comap_eq_preimage_3 V.ι K
  exact Set.ext_iff.mp h v

theorem not_mem_restrict_support_iff {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∉ (restrict_ideal_sheaf K V).support ↔ V.ι v ∉ K.support :=
  not_congr (mem_support_restrict_iff K V v)

theorem exists_restrict_comap_off_center {X X₁ : Scheme.{u}}
    [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (x₁ : ↥X₁)
    (hx₁ : π x₁ ∉ Z.support) :
    ∃ V : X₁.Opens, x₁ ∈ V ∧
      restrict_ideal_sheaf (D.comap π) V =
        restrict_ideal_sheaf (transform_ideal_sheaf π Z D) V * restrict_ideal_sheaf (pullback_ideal_sheaf π Z) V ^ 1 := by
  refine ⟨π ⁻¹ᵁ Z.support.compl, hx₁, ?_⟩
  rw [restrict_transform_off_center_1 π Z D _ le_rfl,
    restrict_exceptional_off_center π Z _ le_rfl, pow_one,
    Scheme.IdealSheafData.mul_top]

theorem coordinate_stratum_of_mem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (Z D : X.IdealSheafData) (S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    (↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X) := by
  have hle : restrict_ideal_sheaf D U ≤ restrict_ideal_sheaf Z U := by
    rw [hD, int_109]
    exact c.coordinate_stratum_ideal_mono (Finset.singleton_subset_iff.mpr hj)
  intro x hx
  obtain ⟨v, wed_100⟩ : ∃ v : ↥U.toScheme, U.ι v = x := ⟨⟨x, hx.2⟩, rfl⟩
  have h1 : v ∈ (restrict_ideal_sheaf Z U).support := by
    rw [mem_support_restrict_iff, wed_100]
    exact hx.1
  have h2 : v ∈ (restrict_ideal_sheaf D U).support := Scheme.IdealSheafData.support_antitone hle h1
  rw [mem_support_restrict_iff, wed_100] at h2
  exact h2

theorem coordinate_stratum_of_not_mem {X : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : EtaleCoordinateChart p U m) (Z D : X.IdealSheafData)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (int_109 : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    (x : ↥X) (hxU : x ∈ U) (h_loc_21712 : x ∈ Z.support) :
    ¬ ((↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X)) := by
  intro hsub
  obtain ⟨i, hi⟩ := exists_complement_index m S hj
  have hD' : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {complement_order_embedding m S i} := by
    rw [hi]; exact hD
  have hG : restrict_ideal_sheaf (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)
      = (c.restrict_etale_chart hU Z S int_109).coordinate_stratum_ideal_1 {i} :=
    c.restrict_coordinate_to_stratum hU Z S int_109 i D hD'
  have h_loc_21380 : ideal_sheaf_condition_3 (restrict_ideal_sheaf (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)) := by
    refine ideal_condition_of_local_coordinate
      (p := (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) _ ?_
    intro y
    refine ⟨⊤, trivial, m - S.card, (c.restrict_etale_chart hU Z S int_109).restricted_etale_chart ⊤,
      Or.inr ⟨i, ?_⟩⟩
    rw [hG]
    exact (c.restrict_etale_chart hU Z S int_109).restrict_coordinate_stratum ⊤ {i}
  have szp_100 : ∀ y : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme,
      y ∈ (restrict_ideal_sheaf (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).support := by
    intro y
    rw [mem_support_restrict_iff]
    have hyU : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (U : Set ↥X) := y.2
    have h_loc_17408 : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑Z.support : Set ↥X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι Z]
      exact Set.mem_range_self _
    have hmem : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑D.support : Set ↥X) :=
      hsub ⟨h_loc_17408, hyU⟩
    have h2 : ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈
        (↑(D.comap Z.subschemeι).support : Set ↥Z.subscheme) := by
      rw [support_comap_eq_preimage_3 Z.subschemeι D]
      exact hmem
    exact h2
  obtain ⟨z, hz⟩ : ∃ z : ↥Z.subscheme, Z.subschemeι z = x := by
    have hxr : x ∈ Set.range (⇑Z.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι Z]
      exact h_loc_21712
    exact hxr
  have h_loc_11508 : z ∈ Z.subschemeι ⁻¹ᵁ U := by
    show Z.subschemeι z ∈ U
    rw [hz]
    exact hxU
  obtain ⟨y₀, -⟩ : ∃ y₀ : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme, (Z.subschemeι ⁻¹ᵁ U).ι y₀ = z :=
    ⟨⟨z, h_loc_11508⟩, rfl⟩
  exact h_loc_21380.irreducible_component_not_subset_support
    (irreducibleComponent_mem_irreducibleComponents y₀) (fun w _ => szp_100 w)

theorem boundary_transform_condition : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
      boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (transform_ideal_sheaf π Z D).comap U'.ι * ((pullback_ideal_sheaf π Z).comap U'.ι) ^ ε := by
  intro T hV Z h_arg_5220 h_loc_23664 X' π hπ D hD x'
  have : AlgebraicGeometry.IsNoetherian T.scheme := hV.is_noetherian_of_ideal_morphism
  have : NoetherianSpace ↥T.scheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian X' := noetherian_of_ideal_morphism hπ
  have : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  by_cases hx : π x' ∈ Z.support
  · obtain ⟨U, hxU, m, c, a, S, h_arg_950, hnone, hsome, hZU⟩ := h_loc_23664.exists_siegel_combination_matrix hx
    obtain ⟨i, hi, h_loc_20039⟩ := List.mem_iff_getElem.mp hD
    have hx'U : x' ∈ π ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, B, h_arg_12683⟩ :
        ∃ (s : Fin m) (_ : s ∈ S) (B : PullbackChart π c S s), x' ∈ B.domain := by
      obtain ⟨s, hs, hmem⟩ := ideal_morphism_restrict π c S hπ hZU x' hx'U
      exact ⟨s, hs, _, hmem⟩
    cases hai : a i with
    | none =>
      have h_loc_309 : restrict_ideal_sheaf D U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [h_loc_20039] at h1
      refine ⟨B.domain, 0, h_arg_12683, Or.inl rfl, ?_, ?_⟩
      · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
        obtain ⟨V, hxV, h_arg_14421⟩ := hV'
        exact absurd (h_arg_14421 ⟨hx, hxV⟩)
          (not_mem_support_of_restrict_eq_top D U _ hxU h_loc_309)
      · show restrict_ideal_sheaf (D.comap π) B.domain =
          restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain *
            restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain ^ 0
        rw [B.restrict_comap_top D h_loc_309, B.transform_restrict_eq_top Z D h_loc_309,
          pow_zero, mul_one]
    | some t =>
      have h_loc_16229 : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {t} := by
        have h1 := hsome i hi t hai
        rwa [h_loc_20039] at h1
      by_cases htS : t ∈ S
      · by_cases polynomial_criterion_of_level_bounds : t = s
        · rw [polynomial_criterion_of_level_bounds] at h_loc_16229
          have automorphy_function_size : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              coordinate_stratum_of_mem T.structure_morphism_to_spec c Z D S s hs hZU h_loc_16229⟩
          refine ⟨B.domain, 1, h_arg_12683, Or.inr rfl, ⟨fun _ => automorphy_function_size, fun _ => rfl⟩, ?_⟩
          show restrict_ideal_sheaf (D.comap π) B.domain =
            restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain *
              restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain ^ 1
          rw [B.comap_boundary_eq_coordinate D h_loc_16229,
            B.transform_pivot_ideal_eq_top Z D hs hZU h_loc_16229,
            B.restrict_pullback_eq_stratum_ideal Z hs hZU, pow_one,
            Scheme.IdealSheafData.top_mul]
        · have automorphy_function_size : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              coordinate_stratum_of_mem T.structure_morphism_to_spec c Z D S t htS hZU h_loc_16229⟩
          refine ⟨B.domain, 1, h_arg_12683, Or.inr rfl, ⟨fun _ => automorphy_function_size, fun _ => rfl⟩, ?_⟩
          show restrict_ideal_sheaf (D.comap π) B.domain =
            restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain *
              restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain ^ 1
          rw [B.boundary_transform_eq_coordinate_product D t htS polynomial_criterion_of_level_bounds h_loc_16229,
            B.pullback_chart_coordinate_divisor Z D hs hZU t htS polynomial_criterion_of_level_bounds h_loc_16229,
            B.restrict_pullback_eq_stratum_ideal Z hs hZU, pow_one]
      · refine ⟨B.domain, 0, h_arg_12683, Or.inl rfl, ?_, ?_⟩
        · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
          exfalso
          obtain ⟨V, hxV, h_arg_14421⟩ := hV'
          obtain ⟨W, hxW, h_le_5096⟩ :
              ∃ W : T.scheme.affineOpens, π x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.exists_affine_open_subset
            exact (⟨hxU, hxV⟩ : π x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := h_le_5096.trans inf_le_left
          have hWV : W.1 ≤ V := h_le_5096.trans inf_le_right
          have hZW := restrict_coordinate_ideal hWU c Z S hZU
          have h_loc_2549 := restrict_coordinate_ideal hWU c D {t} h_loc_16229
          refine coordinate_stratum_of_not_mem T.structure_morphism_to_spec W.2
            (c.exists_algebraically_closed_lift hWU) Z D S t htS hZW h_loc_2549 (π x') hxW hx ?_
          intro w hw
          exact h_arg_14421 ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        · show restrict_ideal_sheaf (D.comap π) B.domain =
            restrict_ideal_sheaf (transform_ideal_sheaf π Z D) B.domain *
              restrict_ideal_sheaf (pullback_ideal_sheaf π Z) B.domain ^ 0
          rw [B.restrict_comap_coordinate_divisor D t htS h_loc_16229,
            B.coordinate_divisor_outside_center Z D hs hZU t htS h_loc_16229, pow_zero, mul_one]
  · obtain ⟨V, hxV, h_loc_21031⟩ := exists_restrict_comap_off_center π Z D x' hx
    refine ⟨V, 1, hxV, Or.inr rfl, ?_, h_loc_21031⟩
    refine ⟨fun _ => ⟨Z.support.compl, hx, ?_⟩, fun _ => rfl⟩
    intro y hy
    exact absurd hy.1 hy.2

end SchemeGeometry_7

end
