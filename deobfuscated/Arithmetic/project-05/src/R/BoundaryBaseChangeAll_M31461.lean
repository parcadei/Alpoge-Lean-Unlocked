import Mathlib
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.OrderLocusSubsetSupport_M99909
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M81686
import R.IdealSpecializationAxioms_M37858
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.CubicSplittingHeightTransfer_M15555
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.SpecializationOfShift_M52668
import R.FlatPullbackIdealTower_M87116
import R.BoundaryLengthLeTerminal_M44925
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeConstructions_1

theorem boundary_base_change_all
    (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (polar_bilinear_form : scheme_parameter_type.{u})
    (hspec : ∀ i : ℕ, BoundaryBaseChangeCompatibility P i (A i) polar_bilinear_form)
    (hshift : IdealSheafShiftPrinciple P A)
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (h_le_52 : (SchemeGeometry_3.pullback_scheme_with_ideal S q).dim ≤ T.dim)
    (h_le_7456 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (SchemeGeometry_3.pullback_scheme_with_ideal S q).base
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).mult (H.comap q))
    (h_arg_14400 : ideal_sheaves_over_field (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec [H.comap q]) :
    compatible_blowup_sequences q
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S₀ _ i => A i S₀)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q) (H.comap q)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S₀ _ i => A i S₀) S H).boundary_tower_of_maximal.toBlowupSequence_1 := by
  have h_loc_20465 : SchemeGeometry_3.pullback_ideal_order S q S.boundary.length
      = (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length := SchemeGeometry_3.pullback_ideal_order_eq_boundary_length S q
  have h_loc_22449 := SchemeGeometry_3.shifted_boundary_rule P hmono A polar_bilinear_form hspec hshift h_loc_6437 hinv T h_le_7061 S q hV hO
    h_loc_13833 hV' h_le_52 S.boundary.length le_rfl
  rw [h_loc_20465] at h_loc_22449
  have h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType
      ((SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length).proj
        (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length).length ≫ S.structure_morphism_to_spec) :=
    BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 S hV _ _ le_rfl
  have h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
      ((SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).proj
        (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).length
        ≫ (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec) :=
    BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' _ _
      le_rfl
  have hF := SchemeModification.induction_of_splitting_height h_loc_6437 hinv P hmono A polar_bilinear_form hspec T h_le_7061 S
    hV hO h_loc_13833 H h_arg_9574 S.boundary.length le_rfl
  have hF' := SchemeModification.induction_of_splitting_height h_loc_6437 hinv P hmono A polar_bilinear_form hspec T h_le_7061
    (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' (SchemeModification.pullback_order_bound S q hV hO) h_le_52 (H.comap q)
    h_arg_14400 (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length le_rfl
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have h_loc_12522 : ∀ x : ↥(SchemeGeometry_3.pullback_scheme_with_ideal S q).scheme,
      ideal_order_at (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
    SchemeModification.pullback_order_bound S q hV hO
  have h_loc_19050 : (SchemeAlgebra.tower_terminal_scheme S
      (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) h_loc_16636
      [SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    h_loc_6437.terminal_boundary_extension_condition hV _ h_loc_16636 _ _ h_loc_13833
  have h_loc_16544 : P (SchemeAlgebra.tower_terminal_scheme S
      (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) h_loc_16636
      [SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
      S.boundary.length).dim := hmono _ _ h_loc_19050 h_le_7061
  have h_loc_15861 : ideal_sheaves_over_field
      ((SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length).proj
        (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length).length ≫ S.structure_morphism_to_spec)
      ([SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) H] ++
        List.drop S.boundary.length
          ((SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length).boundary
            (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length).length)) := by
    simpa [SchemeGeometry_1.terminal_transform_eq_iterate] using
      proper_center_of_order_condition h_loc_6437 S hV hO H (@hH hV.membership_eq)
        (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) hF.2.2 _ le_rfl
  have hVU := BlowupSequence_2.tower_boundary_extension h_loc_6437 S hV
    (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) h_loc_16636
    [SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) H]
    S.boundary.length h_loc_15861
  have h_loc_12345 : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q)
      (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) h_finite_37
      [SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) (H.comap q)]
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).dim ≤ T.dim :=
    h_loc_6437.terminal_boundary_extension_condition hV' _ h_finite_37 _ _ h_le_52
  have h_loc_15150 : P (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q)
      (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) h_finite_37
      [SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) (H.comap q)]
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).dim := hmono _ _ h_loc_12345 h_le_7061
  have h_loc_13338 : ideal_sheaves_over_field
      ((SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).proj
        (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).length
        ≫ (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec)
      ([SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) (H.comap q)] ++
        List.drop (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length
          ((SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
            (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).boundary
            (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
              (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).length)) := by
    simpa [SchemeGeometry_1.terminal_transform_eq_iterate] using
      proper_center_of_order_condition h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV'
        (SchemeModification.pullback_order_bound S q hV hO) (H.comap q) (@h_le_7456 hV'.membership_eq)
        (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) hF'.2.2 _ le_rfl
  have hVU' := BlowupSequence_2.tower_boundary_extension h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV'
    (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) h_finite_37
    [SchemeGeometry_1.terminal_transform (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) (H.comap q)]
    (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length h_loc_13338
  have hsep : BlowupSequence_2.tower_stage_condition_1 S
      (SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length) S.boundary.length := hF.1
  have h_loc_24606 : BlowupSequence_2.tower_stage_condition_1 (SchemeGeometry_3.pullback_scheme_with_ideal S q)
      (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length)
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length := hF'.1
  simp only [SchemeAlgebra.invariant_tower_eq_extension]
  exact SchemePoint.boundary_base_change_zero (P := P) (A := A) (polar_bilinear_form := polar_bilinear_form) (S := S) (q := q)
    (s := SchemeModification.transformed_ideal_tower_1 hinv T A S S.boundary.length)
    (s' := SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length)
    (IsHypersurfacePresentation := h_loc_22449) (h_loc_16636 := h_loc_16636) (h_finite_37 := h_finite_37) (hinv := hinv) (T := T) (h_loc_6437 := h_loc_6437)
    (hspec := hspec 0) (H := H) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_loc_12522 := h_loc_12522)
    (h_loc_19050 := h_loc_19050) (h_loc_16544 := h_loc_16544) (hVU := hVU) (h_loc_12345 := h_loc_12345) (h_loc_15150 := h_loc_15150) (hVU' := hVU')
    (hsep := hsep) (h_loc_24606 := h_loc_24606)

theorem scheme_induction_of_modification
    (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u})
    (h_arg_1177 : _root_.SchemeGeometry_7.SchemeMorphisms.IdealSpecializationAxioms)
    (h_arg_489 : _root_.SchemeGeometry_7.SchemeModification.tower_scheme_resolution_condition.{u})
    (h_arg_13362 : _root_.SchemeGeometry_7.SchemeModification.boundary_resolution_condition_1.{u})
    (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (polar_bilinear_form : scheme_parameter_type.{u})
    (hspec : ∀ i : ℕ, BoundaryBaseChangeCompatibility P i (A i) polar_bilinear_form)
    (hshift : IdealSheafShiftPrinciple P A)
    (T T' : SchemeOverField.{u}) (h_le_7061 : P T.dim) (h_loc_23183 : P T'.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (h_arg_5674 : ∀ D ∈ S.boundary, D ≠ ⊤)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (h_le_52 : (SchemeGeometry_3.pullback_scheme_with_ideal S q).dim ≤ T'.dim)
    (h_le_7456 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (SchemeGeometry_3.pullback_scheme_with_ideal S q).base
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).mult (H.comap q))
    (h_arg_14400 : ideal_sheaves_over_field (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec [H.comap q]) :
    compatible_blowup_sequences q
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T' (specialization_by_dimension A T')
        (SchemeGeometry_3.pullback_scheme_with_ideal S q) (H.comap q)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (specialization_by_dimension A T) S H).boundary_tower_of_maximal.toBlowupSequence_1 := by
  rcases le_total T.dim T'.dim with hle | hle
  · rw [normalized_scheme_with_ideal h_loc_6437 hinv A T T' hle S hV h_loc_13833 H]
    exact boundary_base_change_all h_loc_6437 hinv P hmono A polar_bilinear_form hspec hshift T' h_loc_23183 S hV hO
      (le_trans h_loc_13833 hle) H hH h_arg_9574 q hV' h_le_52 h_le_7456 h_arg_14400
  · rw [normalized_scheme_with_ideal h_loc_6437 hinv A T' T hle (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' h_le_52
      (H.comap q)]
    exact boundary_base_change_all h_loc_6437 hinv P hmono A polar_bilinear_form hspec hshift T h_le_7061 S hV hO h_loc_13833
      H hH h_arg_9574 q hV' (le_trans h_le_52 hle) h_le_7456 h_arg_14400

end SchemeConstructions_1

end SchemeGeometry_7

end
