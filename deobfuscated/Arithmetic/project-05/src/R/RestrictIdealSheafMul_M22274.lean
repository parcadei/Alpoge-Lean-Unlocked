import Mathlib
import R.CompBaseApply_M09175
import R.TransformEqComapConstruction_M47406
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.BlowupChartCoordinateApply_M68617
import R.NotMemSupportOfRestrictEqTop_M78761
import R.TransformBoundaryLength_M82921
import R.RestrictCoordinateIdeal_M86799
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.ExistsBoundaryCoordinateChart_M37355
import R.MemSupportComapOfMemSupport_M17658
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem restrict_ideal_sheaf_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens) :
    restrict_ideal_sheaf (I * J) U = restrict_ideal_sheaf I U * restrict_ideal_sheaf J U :=
  Scheme.IdealSheafData.ideal_sheaf_comap_mul I J U.ι

private theorem restricted_chart_structure_comp {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U) :
    (π.resLE U V hV ≫ c.map) ≫ structure_morphism k m = V.ι ≫ (π ≫ p) := by
  have h1 : π.resLE U V hV ≫ U.ι = V.ι ≫ π := by simp
  rw [Category.assoc, c.scheme_relation, ← Category.assoc, h1, Category.assoc]

private theorem etale_restricted_chart_1 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    AlgebraicGeometry.Etale (π.resLE U V hV ≫ c.map) := by
  have := he
  have := c.scheme_compatibility_2
  infer_instance

def EtaleCoordinateChart.etale_chart_restrict_pullback {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) : EtaleCoordinateChart (π ≫ p) V m where
  map := π.resLE U V hV ≫ c.map
  scheme_relation := restricted_chart_structure_comp p π c V hV
  scheme_compatibility_2 := etale_restricted_chart_1 p π c V hV he

theorem EtaleCoordinateChart.restricted_chart_coordinates {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    (EtaleCoordinateChart.etale_chart_restrict_pullback p π c V hV he).map = π.resLE U V hV ≫ c.map := rfl

theorem EtaleCoordinateChart.etale_chart_coordinate_family {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) (S : Finset (Fin m)) :
    (EtaleCoordinateChart.etale_chart_restrict_pullback p π c V hV he).coordinate_stratum_ideal_1 S =
      (c.coordinate_stratum_ideal_1 S).comap (π.resLE U V hV) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restricted_chart_coordinates,
    Scheme.IdealSheafData.comap_comp]

theorem disjoint_support_ideal_condition {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (A B : X.IdealSheafData) (hA : ideal_sheaf_over_field_condition p A) (hB : ideal_sheaf_over_field_condition p B)
    (hAB : Disjoint (A.support : Set X) (B.support : Set X)) :
    ideal_sheaf_over_field_condition p (A * B) := by
  refine field_condition_of_coordinate_stratum (p := p) (A * B) ?_
  intro x
  by_cases hxA : x ∈ A.support
  · have hxB : x ∉ B.support := fun h => Set.disjoint_left.mp hAB hxA h
    obtain ⟨U, m, c, j, hxU, hAU⟩ :=
      exists_boundary_coordinate_chart p A hA x hxA
    refine ⟨U ⊓ B.support.compl, ⟨hxU, hxB⟩, m, c.exists_algebraically_closed_lift inf_le_left, Or.inr ⟨j, ?_⟩⟩
    have h_ne_57 : restrict_ideal_sheaf B (U ⊓ B.support.compl) = ⊤ := by
      refine (restrict_eq_top_iff_disjoint_support ..).mpr ?_
      intro y hy
      exact hy.2
    have hc := restrict_coordinate_ideal (U := U) (V := U ⊓ B.support.compl)
      inf_le_left c A {j} hAU
    rw [restrict_ideal_sheaf_mul, h_ne_57, Scheme.IdealSheafData.mul_top, hc]
  · by_cases hxB : x ∈ B.support
    · obtain ⟨U, m, c, j, hxU, h_subset_127⟩ :=
        exists_boundary_coordinate_chart p B hB x hxB
      refine ⟨U ⊓ A.support.compl, ⟨hxU, hxA⟩, m, c.exists_algebraically_closed_lift inf_le_left, Or.inr ⟨j, ?_⟩⟩
      have h_ne_13 : restrict_ideal_sheaf A (U ⊓ A.support.compl) = ⊤ := by
        refine (restrict_eq_top_iff_disjoint_support ..).mpr ?_
        intro y hy
        exact hy.2
      have hc := restrict_coordinate_ideal (U := U) (V := U ⊓ A.support.compl)
        inf_le_left c B {j} h_subset_127
      rw [restrict_ideal_sheaf_mul, h_ne_13, Scheme.IdealSheafData.top_mul, hc]
    · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
        exists_affine_etale_chart_1 p x (A.support.compl ⊓ B.support.compl) ⟨hxA, hxB⟩
      refine ⟨U, hxU, m, c, Or.inl ?_⟩
      have h_loc_20878 : restrict_ideal_sheaf A (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (restrict_eq_top_iff_disjoint_support ..).mpr ?_
        intro y hy
        exact hy.1
      have h_loc_14064 : restrict_ideal_sheaf B (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (restrict_eq_top_iff_disjoint_support ..).mpr ?_
        intro y hy
        exact hy.2
      have h_ne_13 : restrict_ideal_sheaf A U = ⊤ := restrict_eq_top_of_le A hUW h_loc_20878
      have h_ne_57 : restrict_ideal_sheaf B U = ⊤ := restrict_eq_top_of_le B hUW h_loc_14064
      rw [restrict_ideal_sheaf_mul, h_ne_13, h_ne_57, Scheme.IdealSheafData.mul_top]

private theorem restrict_comap_eq_top_of_disjoint {X X' : Scheme.{u}} (π : X' ⟶ X)
    (B : X.IdealSheafData) (V : X'.Opens) (hV : ∀ y : X', y ∈ V → π.base y ∉ B.support) :
    restrict_ideal_sheaf (B.comap π) V = ⊤ := by
  have hcc : B.comap (V.ι ≫ π) = (B.comap π).comap V.ι := by
    rw [Scheme.IdealSheafData.comap_comp]
  have htop : B.comap (V.ι ≫ π) = ⊤ := by
    refine comap_eq_top_of_avoids_support_1 (V.ι ≫ π) B ?_
    intro y
    have hy : V.ι.base y ∈ Set.range V.ι.base := Set.mem_range_self y
    rw [Scheme.Opens.range_ι] at hy
    have h2 : π.base (V.ι.base y) ∉ B.support := hV _ hy
    simpa using h2
  rw [restrict_ideal_sheaf_eq_comap_1, ← hcc]
  exact htop

theorem comap_ideal_of_ideal_morphism {X X' : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X' ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (Z B : X.IdealSheafData)
    (hπ : ideal_morphism_condition π Z) (hB : ideal_sheaf_over_field_condition p B)
    (h_le_7942 : Disjoint (Z.support : Set X) (B.support : Set X)) :
    ideal_sheaf_over_field_condition (π ≫ p) (B.comap π) := by
  refine field_condition_of_coordinate_stratum (B.comap π) ?_
  intro x'
  by_cases hx : π.base x' ∈ B.support
  · obtain ⟨U, m, c, j, hxU, h_subset_127⟩ :=
      exists_boundary_coordinate_chart p B hB (π.base x') hx
    have h_loc_21712 : π.base x' ∉ Z.support := fun int_109 => (Set.disjoint_left.mp h_le_7942 int_109) hx
    have h_le_5096 : (U ⊓ Z.support.compl : X.Opens) ≤ U := inf_le_left
    have h_loc_12893 : ∀ y : X, y ∈ (U ⊓ Z.support.compl : X.Opens) → y ∉ Z.support :=
      fun y hy => hy.2
    have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl : X.Opens)) :=
      is_iso_off_center hπ (U ⊓ Z.support.compl : X.Opens) h_loc_12893
    have h_loc_20725 : IsIso (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := by
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact hiso
    have he : AlgebraicGeometry.Etale (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := inferInstance
    have hxV : x' ∈ (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) := ⟨hxU, h_loc_21712⟩
    refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens), hxV, m,
      EtaleCoordinateChart.etale_chart_restrict_pullback p π (c.exists_algebraically_closed_lift h_le_5096)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl he, Or.inr ⟨j, ?_⟩⟩
    rw [EtaleCoordinateChart.etale_chart_coordinate_family,
      restrict_comap_1 π B (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl,
      restrict_coordinate_ideal h_le_5096 c B {j} h_subset_127]
  · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
      exists_affine_etale_chart_1 (π ≫ p) x' (π ⁻¹ᵁ B.support.compl) hx
    refine ⟨U, hxU, m, c, Or.inl ?_⟩
    refine restrict_comap_eq_top_of_disjoint π B U ?_
    intro y hy
    have hy' : y ∈ π ⁻¹ᵁ B.support.compl := hUW hy
    exact hy'

theorem transform_mul_eq_mul_comap {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z A B : X.IdealSheafData)
    (h_mem_481 : Disjoint (B.support : Set X) (Z.support : Set X)) :
    transform_ideal_sheaf π Z (A * B) = transform_ideal_sheaf π Z A * B.comap π := by
  have h_loc_10214 : QuasiCompact (ideal_subscheme_inclusion π Z (A * B)) :=
    SchemeGeometry_7.quasi_compact_ideal_inclusion π Z (A * B)
  have hlo_100 : QuasiCompact (ideal_subscheme_inclusion π Z A) :=
    SchemeGeometry_7.quasi_compact_ideal_inclusion π Z A
  refine ideal_eq_of_locally_eq _ _ ?_
  intro x
  by_cases hx : π.base x ∈ Z.support
  · have hxB : π.base x ∉ B.support := fun hB => (Set.disjoint_left.mp h_mem_481 hB) hx
    refine ⟨π ⁻¹ᵁ B.support.compl, ?_, ?_⟩
    · exact hxB
    · have h_loc_14041 : ∀ y : X', y ∈ π ⁻¹ᵁ B.support.compl → π.base y ∉ B.support := by
        intro y hy
        exact hy
      have h_ne_57 : restrict_ideal_sheaf (B.comap π) (π ⁻¹ᵁ B.support.compl) = ⊤ :=
        restrict_comap_eq_top_of_disjoint π B _ h_loc_14041
      have h_loc_23066 : B.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) = ⊤ := by
        rw [Scheme.IdealSheafData.comap_comp]
        exact h_ne_57
      have hD : (A * B).comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π)
          = A.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) := by
        rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul, h_loc_23066, Scheme.IdealSheafData.mul_top]
      rw [restrict_ideal_sheaf_mul, h_ne_57, Scheme.IdealSheafData.mul_top,
        restrict_transform_ideal_sheaf π Z (A * B) (π ⁻¹ᵁ B.support.compl),
        restrict_transform_ideal_sheaf π Z A (π ⁻¹ᵁ B.support.compl)]
      exact transform_congr_of_comap _ _ Z (A * B) Z A rfl hD
  · refine ⟨π ⁻¹ᵁ Z.support.compl, ?_, ?_⟩
    · exact hx
    · have h_loc_14041 : ∀ y : X', y ∈ π ⁻¹ᵁ Z.support.compl → π.base y ∉ Z.support := by
        intro y hy
        exact hy
      rw [transform_away_from_center π Z (A * B) _ h_loc_14041,
        Scheme.IdealSheafData.ideal_sheaf_comap_mul, restrict_ideal_sheaf_mul, restrict_ideal_sheaf_mul,
        transform_away_from_center π Z A _ h_loc_14041]

end SchemeGeometry_7

end
