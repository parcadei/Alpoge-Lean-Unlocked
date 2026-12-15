import Mathlib
import R.ComapSupportComplementEqTop_M17303
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.GeometricFieldCondition_M75363
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem boundary_resolution_empty (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) :
    boundary_resolution_condition (π ≫ p) (pullback_ideal_sheaf π Z) [] := by
  rw [boundary_resolution_iff_pointwise]
  intro x hx
  rw [ideal_sheaf_pullback_eq_comap] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := int_109.exists_siegel_combination_matrix hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := ideal_morphism_restrict π c S hπ hZU x hxU
  refine ⟨(blowup_chart_data π c S hπ hZU s hs).domain, hxs, m,
    (blowup_chart_data π c S hπ hZU s hs).exists_chart_for_parameter_fiber, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact PullbackChart.restrict_pullback_eq_stratum_ideal
      (blowup_chart_data π c S hπ hZU s hs) Z hs hZU

theorem pullback_ideal_over_field (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) :
    ideal_sheaf_over_field_condition (π ≫ p) (pullback_ideal_sheaf π Z) := by
  have hsmooth : Smooth ((pullback_ideal_sheaf π Z).subschemeι ≫ (π ≫ p)) :=
    smooth_of_boundary_resolution (pullback_ideal_sheaf π Z) []
      (boundary_resolution_empty int_109 hπ)
  have h_loc_21380 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := by
    rw [ideal_sheaf_pullback_eq_comap]
    exact hπ.1
  exact (smooth_condition_iff (π ≫ p) (pullback_ideal_sheaf π Z)).mpr ⟨h_loc_21380, hsmooth⟩

private theorem smooth_of_etale_chart {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.scheme_compatibility_2
  have eval2_smul_of_is_homogeneous : Smooth c.map := inferInstance
  have hsa : Smooth (structure_morphism K n) := geometric_field_condition K n
  rw [← c.scheme_relation]
  infer_instance

theorem smooth_comp_of_center_condition [Smooth p] (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := int_109.exists_siegel_combination_matrix hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := ideal_morphism_restrict π c S hπ hZU x hxU
      exact ⟨(blowup_chart_data π c S hπ hZU s hs).domain, hxB,
        smooth_of_etale_chart (blowup_chart_data π c S hπ hZU s hs).exists_chart_for_parameter_fiber⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        scheme_resolution_property_2 X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU eval2_smul_of_is_homogeneous using key
  have h_loc_7411 : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact smooth_of_open_cover (π ≫ p) U h_loc_7411 eval2_smul_of_is_homogeneous

theorem ideal_condition_pullback_exceptional
    (int_109 : boundary_resolution_condition p Z ([] : List X.IdealSheafData)) (hπ : ideal_morphism_condition π Z) :
    ideal_sheaf_over_field_condition (π ≫ p) (pullback_ideal_sheaf π Z) :=
  pullback_ideal_over_field int_109 hπ

theorem smooth_comp_of_empty_boundary [Smooth p]
    (int_109 : boundary_resolution_condition p Z ([] : List X.IdealSheafData)) (hπ : ideal_morphism_condition π Z) :
    Smooth (π ≫ p) :=
  smooth_comp_of_center_condition int_109 hπ

end SchemeGeometry_7
