import Mathlib
import R.SupportSubschemeOpenIdeal_M38065
import R.EtaleCoordinateChart_M97060
import R.OrderZeroOrGe_M89198
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IdentityBoundaryCondition_M00602
import R.ContDiffClmApplyOfContDiff_M10244
import R.RestrictIdealSheafMul_M85815
import R.BoundaryStepSpec_M33294
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.BoundarySubschemeNoetherian_M18104
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.SchemeResolutionCriterion_M45287
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem combined_loci_stage_point (T : SchemeOverField.{u}) (h_mem_1786 : T.admissible_scheme_with_ideal) (x : ↥T.scheme) :
    ideal_order_at T.ideal x ≤ (T.mult : ℕ∞) := h_mem_1786 x

private theorem ideal_sheaf_order_of_finite_type (T : SchemeOverField.{u})
    (h : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec) (h_loc_16078 : T.finite_type_ideal_condition h) :
    ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult := h_loc_16078

private theorem mem_support_of_mem_comap_support_1 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) {y : ↥Y} (hy : y ∈ (I.comap f).support) : f y ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap] at hy
  exact hy

private theorem disjoint_boundary_components (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  have := hV.charZero
  have := hV.membership_eq
  have := hV.smooth
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
    ((smooth_condition_iff T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩)).mp
      (boundary_member_over_field T hV j hj)).2
  have h := scheme_resolution_criterion_1
  unfold boundary_pullback_condition at h
  exact h T.base _ _ eval2_smul_of_is_homogeneous

private theorem boundary_power_mul_residual (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult * SchemeGeometry.boundary_ideal T j hj = T.ideal := by
  have hex : ∃ B, SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult * B = T.ideal :=
    exists_boundary_power_factor T hV j hj
  have h := pow_mul_quotient T.ideal (SchemeGeometry.boundary_ideal_sheaf T j hj) T.mult hex
  simpa [SchemeGeometry.boundary_ideal, pullback_ideal_id,
    Scheme.IdealSheafData.comap_id] using h

theorem boundary_residual_order (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_mem_1786 : T.admissible_scheme_with_ideal) (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (j : ℕ)
    (hj : j < T.boundary.length) :
    is_admissible_center
      ((SchemeGeometry.boundary_ideal T j hj).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  have := hV.charZero
  have := hV.membership_eq
  have := hV.smooth
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian T hV j hj
  have h_le_5527 : SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult *
      SchemeGeometry.boundary_ideal T j hj = T.ideal := boundary_power_mul_residual T hV j hj
  have horder : ∀ x : ↥T.scheme, ideal_order_at T.ideal x =
      (T.mult : ℕ∞) * ideal_order_at (SchemeGeometry.boundary_ideal_sheaf T j hj) x +
        ideal_order_at (SchemeGeometry.boundary_ideal T j hj) x := by
    intro x
    rw [← h_le_5527, ideal_order_mul T.base T.structure_morphism_to_spec, ideal_order_pow T.base T.structure_morphism_to_spec]
  rw [admissible_center_iff]
  intro C hC hsub
  obtain ⟨x, hx⟩ := hC.1.1
  by_cases h_mem_2233 : ∀ y ∈ C, (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ order_at_least_locus T.ideal T.mult
  · have hsep := disjoint_boundary_components T hV j hj
    have hcc : connectedComponent x ⊆ C :=
      component_of_disjoint_components hsep hC hx
    have h_mem_1106 : x ∈ boundary_component_locus T j hj := by
      intro z hz
      exact h_mem_2233 z (hcc hz)
    have hopen : IsOpen (boundary_component_locus T j hj) := is_open_boundary_component_order_locus T hV j hj
    have nonvanishing_on_closed_ball_of_frequently : IsClosed (boundary_component_locus T j hj) := is_closed_boundary_component_locus T hV j hj
    have h_loc_8732 : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (SchemeGeometry.boundary_ideal_sheaf T j hj).support := by
      rw [boundary_ideal_eq_open_subscheme_ideal T j hj hopen]
      have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
          ((ideal_sheaf_of_subscheme_open (T.boundary.get ⟨j, hj⟩)
            ⟨boundary_component_locus T j hj, hopen⟩).support : Set ↥T.scheme) := by
        rw [support_subscheme_open_ideal _ _ nonvanishing_on_closed_ball_of_frequently]
        exact ⟨x, h_mem_1106, rfl⟩
      exact hmem
    have h_mem_1123 : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (SchemeGeometry.boundary_ideal T j hj).support :=
      mem_support_of_mem_comap_support_1 _ _ (hsub hx)
    have h1 : (1 : ℕ∞) ≤ ideal_order_at (SchemeGeometry.boundary_ideal T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (one_le_ideal_order_iff_mem_support _ _).mpr h_mem_1123
    have h2 : (1 : ℕ∞) ≤ ideal_order_at (SchemeGeometry.boundary_ideal_sheaf T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (one_le_ideal_order_iff_mem_support _ _).mpr h_loc_8732
    have h3 : (T.mult : ℕ∞) + 1 ≤ ideal_order_at T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
      calc (T.mult : ℕ∞) + 1 = (T.mult : ℕ∞) * 1 + 1 := by rw [mul_one]
        _ ≤ (T.mult : ℕ∞) * ideal_order_at (SchemeGeometry.boundary_ideal_sheaf        T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) +
            ideal_order_at (SchemeGeometry.boundary_ideal T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
          gcongr
        _ = ideal_order_at T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := (horder _).symm
    have h4 : ideal_order_at T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) ≤ (T.mult : ℕ∞) :=
      combined_loci_stage_point T h_mem_1786 _
    have h5 : (T.mult : ℕ∞) + 1 ≤ (T.mult : ℕ∞) := le_trans h3 h4
    have abv_100 : T.mult + 1 ≤ T.mult := by exact_mod_cast h5
    omega
  · push Not at h_mem_2233
    obtain ⟨y, h_loc_14410, hy⟩ := h_mem_2233
    have hy0 : ideal_order_at T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := by
      rcases order_zero_or_ge T.base T.structure_morphism_to_spec T.ideal T.mult
        (ideal_sheaf_order_of_finite_type T hV.membership_eq h_loc_16078)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) with h | h
      · exact h
      · exact absurd ((mem_order_at_least_locus T.ideal T.mult _).mpr h) hy
    have hle : ideal_order_at (SchemeGeometry.boundary_ideal T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) ≤ 0 := by
      rw [← hy0, horder]
      exact le_add_self
    have h_loc_16021 : ideal_order_at (SchemeGeometry.boundary_ideal T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := le_antisymm hle zero_le
    have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈
        (SchemeGeometry.boundary_ideal T j hj).support :=
      mem_support_of_mem_comap_support_1 _ _ (hsub h_loc_14410)
    rw [← one_le_ideal_order_iff_mem_support, h_loc_16021] at hmem
    simp at hmem

theorem boundary_stage_normalized (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_mem_1786 : T.admissible_scheme_with_ideal) (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (j : ℕ)
    (hj : j < T.boundary.length) (h_arg_13124 : SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤) :
    (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing := by
  have := hV.charZero
  have := hV.membership_eq
  have := hV.quasi_compact
  have := hV.smooth
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
    ((smooth_condition_iff T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩)).mp
      (boundary_member_over_field T hV j hj)).2
  have := eval2_smul_of_is_homogeneous
  have h_finite_134 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) := inferInstance
  exact
    { charZero := hV.charZero
      membership_eq := h_finite_134
      sheaf_membership_identity := boundary_residual_order T hV h_mem_1786 h_loc_16078 j hj
      one_le_mult := hV.one_le_mult
      quasi_compact := hqc
      smooth := eval2_smul_of_is_homogeneous
      scheme_compatibility := SchemeGeometry_8.boundary_stage_boundary T hV j hj }

end SchemeGeometry

end SchemeGeometry_7

end
