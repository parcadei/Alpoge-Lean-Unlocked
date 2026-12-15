import Mathlib
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.ExistsBoundaryCoordinateChart_M37355
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.TransformBoundaryLength_M91976
import R.CubicSplittingHeightTransfer_M17238
import R.LocallyNoetherianTowerObj_M62695

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def scheme_resolution_hypothesis_1 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P Y : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (D : P.IdealSheafData), ideal_sheaf_over_field_condition p D → ideal_sheaf_over_field_condition (g ≫ p) (D.comap g)

private theorem restrict_comap_comm {P Y : Scheme.{u}} (g : Y ⟶ P)
    (I : P.IdealSheafData) {U : P.Opens} {V : Y.Opens} {f : V.toScheme ⟶ U.toScheme}
    (hf : f ≫ U.ι = V.ι ≫ g) :
    restrict_ideal_sheaf (I.comap g) V = (restrict_ideal_sheaf I U).comap f := by
  rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hf]

private theorem restrict_comap_le {P Y : Scheme.{u}} (g : Y ⟶ P)
    {I J : P.IdealSheafData} {U : P.Opens}
    (hle : restrict_ideal_sheaf I U ≤ restrict_ideal_sheaf J U) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    restrict_ideal_sheaf (I.comap g) V ≤ restrict_ideal_sheaf (J.comap g) V := by
  have hf : (Y.homOfLE hV ≫ (g ∣_ U)) ≫ U.ι = V.ι ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [restrict_comap_comm g I hf,
    restrict_comap_comm g J hf]
  exact Scheme.IdealSheafData.comap_mono _ hle

theorem ideal_sheaf_order_condition_1.marked_ideal_order_condition {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : ideal_sheaf_order_condition_1 k p A μ H) :
    ideal_sheaf_over_field_condition p H := by
  refine field_condition_of_coordinate_stratum H ?_
  intro x
  obtain ⟨U, hU, hxU, h_mem_2233⟩ := h x
  rcases h_mem_2233 with ⟨-, htop⟩ | ⟨n, c, j, h_le_936, -⟩
  · obtain ⟨U', m, h_loc_4638, h_loc_21010, -, ⟨c'⟩⟩ := exists_affine_etale_chart_1 p x U hxU
    exact ⟨U', h_loc_4638, m, c', Or.inl (restrict_eq_top_of_le H h_loc_21010 htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_le_936⟩⟩

theorem ideal_sheaf_order_condition_1.smooth_pullback_order_condition {k : Type u} [Field k] [CharZero k]
    {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : ideal_sheaf_order_condition_1 k p A μ H) (hμ : 1 ≤ μ)
    (h_ne_zero_1281 : ∀ y : Y, y ∈ (H.comap g).support →
      ∃ (V : Y.Opens) (n : ℕ) (c : EtaleCoordinateChart (g ≫ p) V n) (j : Fin n),
        y ∈ V ∧ restrict_ideal_sheaf (H.comap g) V = c.coordinate_stratum_ideal_1 {j}) :
    ideal_sheaf_order_condition_1 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  intro y
  by_cases hy : y ∈ (H.comap g).support
  · obtain ⟨V, n, c, j, hyV, analytic_polynomial_condition_94⟩ := h_ne_zero_1281 y hy
    have hx : g.base y ∈ H.support := (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).mp hy
    obtain ⟨U, hU, hxU, h_mem_2233⟩ := h (g.base y)
    have hle : restrict_ideal_sheaf H U ≤ restrict_ideal_sheaf (ideal_sheaf_transform k p A μ) U := by
      rcases h_mem_2233 with ⟨-, htop⟩ | ⟨n₀, c₀, j₀, h_le_936, parabolic_automorphism_and_mul_inv⟩
      · exact absurd hx (not_mem_support_of_restrict_top H U htop _ hxU)
      · rw [h_le_936]
        exact parabolic_automorphism_and_mul_inv
    have h_mem_349 : y ∈ (V ⊓ g ⁻¹ᵁ U : Y.Opens) := ⟨hyV, hxU⟩
    obtain ⟨V', h_loc_8681, h_mem_1987, h_arg_5117⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens h_mem_349
    have h_le_4693 : V' ≤ V := le_trans h_arg_5117 inf_le_left
    have h_le_6060 : V' ≤ g ⁻¹ᵁ U := le_trans h_arg_5117 inf_le_right
    have heq : restrict_ideal_sheaf (H.comap g) V' = (c.exists_algebraically_closed_lift h_le_4693).coordinate_stratum_ideal_1 {j} :=
      restrict_coordinate_ideal h_le_4693 c (H.comap g) {j} analytic_polynomial_condition_94
    refine ⟨V', h_loc_8681, h_mem_1987, Or.inr ⟨n, c.exists_algebraically_closed_lift h_le_4693, j, heq, ?_⟩⟩
    have hgoal : (c.exists_algebraically_closed_lift h_le_4693).coordinate_stratum_ideal_1 {j} ≤
        restrict_ideal_sheaf (ideal_sheaf_transform k (g ≫ p) (A.comap g) μ) V' := by
      rw [← heq, smooth_chart_pullback k p g A μ]
      exact restrict_comap_le g hle V' h_le_6060
    exact hgoal
  · have h_loc_17507 : IsOpen (((H.comap g).support : Set ↥Y)ᶜ) :=
      (H.comap g).support.2.isOpen_compl
    obtain ⟨V, h_loc_11180, hyV, hVW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⟨((H.comap g).support : Set ↥Y)ᶜ, h_loc_17507⟩ : Y.Opens) from hy)
    refine ⟨V, h_loc_11180, hyV, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro z hz hzV
      have hz2 := hz
      rw [order_at_least_locus_comap_smooth k p g A μ] at hz2
      have hz3 : g.base z ∈ H.support := h.order_locus_subset_support hμ hz2
      have h_loc_4792 : z ∈ (H.comap g).support := (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).mpr hz3
      exact (hVW hzV) h_loc_4792
    · refine (SchemeGeometry_7.restrict_eq_top_iff_disjoint_support _ _).mpr ?_
      intro z hzV
      exact hVW hzV

theorem ideal_sheaf_order_condition_1.smooth_pullback_marked_ideal {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (height_ratio_le : scheme_resolution_hypothesis_1.{u})
    (hH : ideal_sheaf_over_field_condition p H)
    (h : ideal_sheaf_order_condition_1 k p A μ H) (hμ : 1 ≤ μ) :
    ideal_sheaf_order_condition_1 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  refine ideal_sheaf_order_condition_1.smooth_pullback_order_condition g h hμ ?_
  intro y hy
  obtain ⟨V, m, c, j, hyV, heq⟩ :=
    exists_boundary_coordinate_chart (g ≫ p) (H.comap g)
      (height_ratio_le k P Y p g H hH) y hy
  exact ⟨V, m, c, j, hyV, heq⟩

theorem modification_rule_of_scheme_principle
    (height_ratio_le : scheme_resolution_hypothesis_1.{u}) : SchemeModification.boundary_resolution_condition_1.{u} := by
  intro k hk matrix_comparison_of_local_data P p commuting_matrix_polynomial_relation hfp Y g hsg hfg A μ hμ H hH
  exact ideal_sheaf_order_condition_1.smooth_pullback_marked_ideal g height_ratio_le
    (ideal_sheaf_order_condition_1.marked_ideal_order_condition hH) hH hμ

end SchemeGeometry_7

end
