import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.BlowupChartCoordinateApply_M68617
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.SmoothPullbackDifferentialIdeal_M29073
import R.ExistsAffineOpenNeighborhood_M21671
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SurjectiveOfFiniteLocalIdeals_M69294
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.GapIdealCenterAdmissibility_M35643
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem restrict_chart_comp_structure_1 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : EtaleCoordinateChart q U n) :
    (morphismRestrict g U ≫ c.map) ≫ structure_morphism k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.scheme_relation, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem etale_restrict_chart_2 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.scheme_compatibility_2
  infer_instance

def EtaleCoordinateChart.pullback_etale_chart {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q U n) :
    EtaleCoordinateChart (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  scheme_relation := restrict_chart_comp_structure_1 g c
  scheme_compatibility_2 := etale_restrict_chart_2 g c

@[simp] theorem EtaleCoordinateChart.pullback_etale_chart_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q U n) :
    (EtaleCoordinateChart.pullback_etale_chart g c).map = morphismRestrict g U ≫ c.map := rfl

def ideal_sheaf_image {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem scheme_ideal_eq_image {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    ideal_sheaf_image f I = ideal_sheaf_image_1 f I :=
  le_antisymm (sSup_le fun _ blo_104 => Scheme.IdealSheafData.le_map_iff_comap_le.mpr blo_104)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem normalized_gap_ideal_eq (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    SchemeAlgebra.normalized_gap_ideal T wed_100 =
      ⨅ i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx,
        ideal_sheaf_image (SchemeGeometry_4.transform_projection T wed_100 i) ((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i) := by
  have h : ∀ i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx,
      ideal_sheaf_image_1 ((SchemeAlgebra.finite_local_ideals_1 T wed_100).ι i)
          ((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i) =
        ideal_sheaf_image (SchemeGeometry_4.transform_projection T wed_100 i)
          ((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i) :=
    fun _ => (scheme_ideal_eq_image _ _).symm
  show (SchemeAlgebra.finite_local_ideals_1 T wed_100).local_ideal_sheaf = _
  unfold SchemeGeometry_1.FiniteLocalIdeals.local_ideal_sheaf
  exact iInf_congr h

theorem binary_coordinate_ideal_comap_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    SchemeAlgebra.normalized_gap_ideal T wed_100 ≤
      ideal_sheaf_image (SchemeGeometry_4.transform_projection T wed_100 i) ((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i) := by
  refine le_trans (le_of_eq (normalized_gap_ideal_eq T wed_100)) ?_
  exact iInf_le (fun j : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx =>
    ideal_sheaf_image (SchemeGeometry_4.transform_projection T wed_100 j) ((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal j)) i

theorem local_comap_le_coordinate_ideal (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    (SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i) ≤
      (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((binary_coordinate_ideal_comap_1 T wed_100 i).trans_eq (scheme_ideal_eq_image _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem range_open_immersion_subset {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem comap_comm_square {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem local_resolution_of_binary_ideals (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hres : ∀ i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx,
      (SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i) =
        (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i)
    (i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx) :
    @restrict_ideal_sheaf (SchemeAlgebra.scheme_transform T wed_100).scheme
        (SchemeAlgebra.normalized_gap_ideal T wed_100) (SchemeGeometry_4.transform_chart_open T wed_100 i) =
      ((SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i).comap (SchemeGeometry_4.chart_iso T wed_100 i).inv :=
  (SchemeGeometry_4.chart_iso_comap_boundary T wed_100 i (SchemeAlgebra.normalized_gap_ideal T wed_100)).trans
    (congrArg (fun J : (SchemeGeometry_4.local_ideal_scheme T wed_100 i).IdealSheafData =>
      J.comap (SchemeGeometry_4.chart_iso T wed_100 i).inv) (hres i))

theorem gap_basis_membership (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    [AlgebraicGeometry.LocallyOfFiniteType (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec]
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))
    (hres : ∀ i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx,
      (SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i) =
        (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i) :
    ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform T wed_100).base
      (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec (SchemeAlgebra.scheme_transform T wed_100).ideal
      (SchemeAlgebra.boundary_length_1 T) (SchemeAlgebra.normalized_gap_ideal T wed_100) := by
  have := wed_100.charZero
  have := wed_100.smooth
  have := wed_100.membership_eq
  have h_finite_92 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec)
  intro x
  obtain ⟨i, hxi⟩ := SchemeGeometry_4.exists_transform_chart T wed_100 x
  have h_loc_22883 : AlgebraicGeometry.IsAffine (SchemeGeometry_4.local_ideal_scheme T wed_100 i) := hlo_168.is_affine_open_1 i
  have h_loc_14800 : IsAffineOpen (SchemeGeometry_4.transform_chart_open T wed_100 i) :=
    isAffineOpen_opensRange (SchemeGeometry_4.transform_projection T wed_100 i)
  refine ⟨SchemeGeometry_4.transform_chart_open T wed_100 i, h_loc_14800, hxi, ?_⟩
  have h_loc_14810 : SchemeGeometry_4.transform_projection T wed_100 i ≫ SchemeAlgebra.normalized_scheme_projection T wed_100 =
      ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι :=
    coproduct_inclusion_comp_open_family T.scheme (SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i
  have hsub : ∀ y : ↥(SchemeAlgebra.scheme_transform T wed_100).scheme,
      y ∈ (↑(SchemeGeometry_4.transform_chart_open T wed_100 i) :
        Set ↥(SchemeAlgebra.scheme_transform T wed_100).scheme) →
      (SchemeAlgebra.normalized_scheme_projection T wed_100).base y ∈
        (↑((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (SchemeGeometry_4.transform_projection T wed_100 i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (SchemeAlgebra.normalized_scheme_projection T wed_100).base ((SchemeGeometry_4.transform_projection T wed_100 i).base z) =
        ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι.base z := by
      rw [← h_loc_14810]
      rfl
    rw [hz]
    exact range_open_immersion_subset _ ⟨z, rfl⟩
  rcases hlo_168.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, parabolic_automorphism_and_mul_inv⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have h_loc_18248 : y ∈ order_at_least_locus
          ((SchemeAlgebra.gap_basis_ideal T wed_100).comap (SchemeAlgebra.normalized_scheme_projection T wed_100))
          (SchemeAlgebra.boundary_length_1 T) := hy
      rw [order_at_least_locus_comap_smooth T.base T.structure_morphism_to_spec (SchemeAlgebra.normalized_scheme_projection T wed_100)
        (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T)] at h_loc_18248
      have h_le_1393 : (SchemeAlgebra.normalized_scheme_projection T wed_100).base y ∈
          order_at_least_locus (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T) := h_loc_18248
      exact (Set.disjoint_left.mp hdisj) h_le_1393 (hsub y hy2)
    · rw [local_resolution_of_binary_ideals T wed_100 hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, SchemeGeometry_4.transform_etale_chart T wed_100 i c, j, ?_, ?_⟩
    · rw [local_resolution_of_binary_ideals T wed_100 hres i, hloc]
      exact (SchemeGeometry_4.chart_coordinate_stratum_eq T wed_100 i c {j}).symm
    · have h_loc_19295 : c.coordinate_stratum_ideal_1 {j} ≤
          (ideal_sheaf_transform T.base T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T wed_100)
            (SchemeAlgebra.boundary_length_1 T)).comap
            ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι := parabolic_automorphism_and_mul_inv
      have hmax : ideal_sheaf_transform (SchemeAlgebra.scheme_transform T wed_100).base
            (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
            (SchemeAlgebra.scheme_transform T wed_100).ideal (SchemeAlgebra.boundary_length_1 T) =
          (ideal_sheaf_transform T.base T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T wed_100)
            (SchemeAlgebra.boundary_length_1 T)).comap (SchemeAlgebra.normalized_scheme_projection T wed_100) :=
        smooth_pullback_differential_ideal T.base T.structure_morphism_to_spec (SchemeAlgebra.normalized_scheme_projection T wed_100)
          (SchemeAlgebra.boundary_length_1 T - 1) (SchemeAlgebra.gap_basis_ideal T wed_100)
      have h1 : (SchemeGeometry_4.transform_etale_chart T wed_100 i c).coordinate_stratum_ideal_1 {j}
          = (c.coordinate_stratum_ideal_1 {j}).comap (SchemeGeometry_4.chart_iso T wed_100 i).inv :=
        SchemeGeometry_4.chart_coordinate_stratum_eq T wed_100 i c {j}
      have h2 := comap_comm_square (SchemeGeometry_4.transform_chart_open T wed_100 i).ι
        (SchemeAlgebra.normalized_scheme_projection T wed_100)
        (SchemeGeometry_4.chart_iso T wed_100 i).inv ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι
        (SchemeGeometry_4.chart_iso_inv_comp_open T wed_100 i)
        (ideal_sheaf_transform T.base T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T wed_100)
          (SchemeAlgebra.boundary_length_1 T))
      have h3 : (c.coordinate_stratum_ideal_1 {j}).comap (SchemeGeometry_4.chart_iso T wed_100 i).inv ≤
          ((ideal_sheaf_transform T.base T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T wed_100)
            (SchemeAlgebra.boundary_length_1 T)).comap
              ((SchemeAlgebra.finite_local_ideals_1 T wed_100).domains_open i).ι).comap
            (SchemeGeometry_4.chart_iso T wed_100 i).inv :=
        Scheme.IdealSheafData.comap_mono _ h_loc_19295
      show (SchemeGeometry_4.transform_etale_chart T wed_100 i c).coordinate_stratum_ideal_1 {j} ≤
        restrict_ideal_sheaf (ideal_sheaf_transform (SchemeAlgebra.scheme_transform T wed_100).base
          (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
          (SchemeAlgebra.scheme_transform T wed_100).ideal (SchemeAlgebra.boundary_length_1 T))
          (SchemeGeometry_4.transform_chart_open T wed_100 i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem local_binary_coordinate_condition (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))
    (hres : ∀ i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx,
      (SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i) =
        (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i)
    (x : ↥(SchemeAlgebra.scheme_transform T wed_100).scheme) :
    local_ideal_sheaf_condition (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      [SchemeAlgebra.normalized_gap_ideal T wed_100] x := by
  obtain ⟨i, hxi⟩ := SchemeGeometry_4.exists_transform_chart T wed_100 x
  have h1 := SchemeGeometry_4.chart_iso_comap_boundary T wed_100 i (SchemeAlgebra.normalized_gap_ideal T wed_100)
  rcases hlo_168.dichotomy i with ⟨h_arg_378, htop⟩ | ⟨n, c, j, hlocal, h_arg_3500⟩
  · have h2 : ((SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i)).comap
        (SchemeGeometry_4.chart_iso T wed_100 i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec := by
      have := SchemeAlgebra.normalized_projection_smooth T wed_100
      have := wed_100.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      exists_affine_etale_chart_1 (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec x
        (SchemeGeometry_4.transform_chart_open T wed_100 i) hxi
    have h_loc_518 : restrict_ideal_sheaf (SchemeAlgebra.normalized_gap_ideal T wed_100) U = ⊤ := by
      apply restrict_eq_top_of_le <;> assumption
    refine boundary_chart_criterion ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t exists_log_height_bound_of_monic _hst
      simp at exists_log_height_bound_of_monic
    · intro r hr h_arg_8702
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact h_loc_518
    · intro r _hr t exists_log_height_bound_of_monic
      simp at exists_log_height_bound_of_monic
  · have h2 : ((SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i)).comap
        (SchemeGeometry_4.chart_iso T wed_100 i).inv = (SchemeGeometry_4.transform_etale_chart T wed_100 i c).coordinate_stratum_ideal_1 {j} := by
      rw [hres i, hlocal, SchemeGeometry_4.chart_coordinate_stratum_eq]
    have key := h1.trans h2
    refine boundary_chart_criterion
      ⟨SchemeGeometry_4.transform_chart_open T wed_100 i, hxi, n, SchemeGeometry_4.transform_etale_chart T wed_100 i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t h_arg_2271 _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t exists_log_height_bound_of_monic
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj exists_log_height_bound_of_monic
      exact key

theorem normalized_affine_cover_reduction (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T))
    (hres : ∀ i : (SchemeAlgebra.finite_local_ideals_1 T wed_100).idx,
      (SchemeAlgebra.normalized_gap_ideal T wed_100).comap (SchemeGeometry_4.transform_projection T wed_100 i) =
        (SchemeAlgebra.finite_local_ideals_1 T wed_100).binary_coordinate_ideal i)
    (eval2_smul_of_is_homogeneous : ideal_sheaf_over_field_condition (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      (SchemeAlgebra.normalized_gap_ideal T wed_100)) :
    ideal_sheaves_over_field (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      [SchemeAlgebra.normalized_gap_ideal T wed_100] := by
  refine (boundary_condition_iff _ _).mpr
    ⟨?_, fun x => local_binary_coordinate_condition T wed_100 hlo_168 hres x⟩
  intro D hD
  have hD' : D = SchemeAlgebra.normalized_gap_ideal T wed_100 := List.mem_singleton.mp hD
  subst hD'
  exact eval2_smul_of_is_homogeneous

end SchemeGeometry_7

end
