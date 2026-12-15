import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.LintegralWeightedMeasureLe_M77298
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.ExistsBoundAfterMatrixMap_M81686
import R.ResolutionStepOfSmooth_M49351
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.MemSupportOfEq_M04737
import R.BoundaryRelationCongrRight_M51299
import R.BoundaryLengthLeTerminal_M44925
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry_3

theorem specialization_of_shift
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (polar_bilinear_form : scheme_parameter_type.{u})
    (hspec : ∀ i : ℕ, BoundaryBaseChangeCompatibility P i (A i) polar_bilinear_form)
    (hshift : IdealSheafShiftPrinciple P A)
    (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim)
    (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (h_le_52 : (SchemeGeometry_3.pullback_scheme_with_ideal S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    Nonempty (ReindexedSchemeTowerMap q
      (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_ideal_order S q j)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeModification.transformed_ideal_tower_1 hinv T A S j).boundary_tower_of_maximal.toBlowupSequence_1) := by
  classical
  have : AlgebraicGeometry.Flat q := inferInstance
  revert hj
  induction j with
  | zero =>
    intro _
    have h_loc_13266 : SchemeModification.transformed_ideal_tower_1 hinv T A S 0
        = SchemeGeometry_7.ideal_sheaf_tower S.structure_morphism_to_spec S.ideal S.mult S.boundary :=
      SchemeAlgebra.specialization_induction_step hinv T (fun S₀ _ i => A i S₀) S
    have h_loc_22138 : SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_ideal_order S q 0)
        = SchemeGeometry_7.ideal_sheaf_tower (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec
            (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal (SchemeGeometry_3.pullback_scheme_with_ideal S q).mult
            (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary := by
      rw [SchemeGeometry_3.pullback_ideal_order_zero]
      exact SchemeAlgebra.specialization_induction_step hinv T (fun S₀ _ i => A i S₀)
        (SchemeGeometry_3.pullback_scheme_with_ideal S q)
    rw [h_loc_13266, h_loc_22138]
    simp only [SchemeGeometry_7.IdealSheafTowerWithProjections.maximal_boundary_tower]
    refine ⟨ReindexedSchemeTowerMap.tower_map_avoiding_centers q _ ?_ _ ?_⟩
    · intro i hi
      simp at hi
    · simp
  | succ j ih =>
    intro hj1
    have h_mem_2158 : j < S.boundary.length := Nat.lt_of_succ_le hj1
    obtain ⟨D⟩ := ih (Nat.le_of_succ_le hj1)
    have h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemeModification.transformed_ideal_tower_1 hinv T A S j).proj
            (SchemeModification.transformed_ideal_tower_1 hinv T A S j).length ≫ S.structure_morphism_to_spec) :=
      BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 S hV _ _ le_rfl
    have h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
              (SchemeGeometry_3.pullback_ideal_order S q j)).proj
            (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
              (SchemeGeometry_3.pullback_ideal_order S q j)).length
          ≫ (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec) :=
      BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV'
        _ _ le_rfl
    have hm : 1 ≤ S.mult := hV.one_le_mult
    have h_loc_19050 : (SchemeAlgebra.tower_terminal_scheme S
          (SchemeModification.transformed_ideal_tower_1 hinv T A S j) h_loc_16636 [] 0).dim ≤ T.dim :=
      h_loc_6437.terminal_boundary_extension_condition (T := T) hV (SchemeModification.transformed_ideal_tower_1 hinv T A S j) h_loc_16636 [] 0 h_loc_13833
    have h_loc_16544 :
        P (SchemeAlgebra.tower_terminal_scheme S (SchemeModification.transformed_ideal_tower_1 hinv T A S j) h_loc_16636 [] 0).dim :=
      hmono _ _ h_loc_19050 h_le_7061
    have hVU := SchemeModification.terminal_scheme_empty_boundary h_loc_6437 S hV
      (SchemeModification.transformed_ideal_tower_1 hinv T A S j) h_loc_16636
    have h_loc_12345 : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
            (SchemeGeometry_3.pullback_ideal_order S q j)) h_finite_37 [] 0).dim ≤ T.dim :=
      h_loc_6437.terminal_boundary_extension_condition (T := T) hV'
        (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_ideal_order S q j))
        h_finite_37 [] 0 h_le_52
    have h_loc_15150 : P (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
            (SchemeGeometry_3.pullback_ideal_order S q j)) h_finite_37 [] 0).dim :=
      hmono _ _ h_loc_12345 h_le_7061
    have hVU' := SchemeModification.terminal_scheme_empty_boundary h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV'
      (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_ideal_order S q j))
      h_finite_37
    have h_loc_12522 : ∀ x : ↥(SchemeGeometry_3.pullback_scheme_with_ideal S q).scheme,
        ideal_order_at (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
      fun x => SchemeModification.pullback_order_bound S q hV hO x
    have h_loc_3490 : SchemeModification.transformed_ideal_tower_1 hinv T A S (j + 1)
        = SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) S
            (SchemeModification.transformed_ideal_tower_1 hinv T A S j) [] 0 j :=
      SchemeAlgebra.boundary_specialization_induction_step hinv T (fun S₀ _ i => A i S₀) S j
    by_cases h_loc_9472 : (S.boundary[j]'h_mem_2158).comap q = ⊤
    · have h_loc_23207 : SchemeGeometry_3.pullback_ideal_order S q (j + 1) = SchemeGeometry_3.pullback_ideal_order S q j :=
        SchemeGeometry_3.pullback_ideal_order_succ_of_top S q j h_mem_2158 h_loc_9472
      rw [h_loc_3490, h_loc_23207]
      have h_lt_1348 : j < ((SchemeModification.transformed_ideal_tower_1 hinv T A S j).boundary
          (SchemeModification.transformed_ideal_tower_1 hinv T A S j).length).length :=
        lt_of_lt_of_le h_mem_2158
          (SchemeGeometry_3.boundary_length_le_terminal S (SchemeModification.transformed_ideal_tower_1 hinv T A S j))
      have h_loc_6465 : (((SchemeModification.transformed_ideal_tower_1 hinv T A S j).boundary
              (SchemeModification.transformed_ideal_tower_1 hinv T A S j).length).get ⟨j, h_lt_1348⟩).comap D.terminal_tower_map
          = ⊤ := by
        rw [List.get_eq_getElem]
        exact SchemeGeometry_3.terminal_boundary_comap_eq_top S q
          (SchemeModification.transformed_ideal_tower_1 hinv T A S j)
          (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
            (SchemeGeometry_3.pullback_ideal_order S q j)) D h_loc_6437 hV hV' j h_mem_2158 h_loc_9472
      exact AffineScheme_1.boundary_tower_comparison P A polar_bilinear_form j S q
        (SchemeModification.transformed_ideal_tower_1 hinv T A S j)
        (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_ideal_order S q j))
        D h_loc_16636 h_loc_6437 (hspec j) hV hm hO h_loc_16544 hVU h_lt_1348 h_loc_6465 hinv T h_loc_19050
    · have h_loc_23207 : SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
            (SchemeGeometry_3.pullback_ideal_order S q (j + 1))
          = SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) (SchemeGeometry_3.pullback_scheme_with_ideal S q)
              (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
                (SchemeGeometry_3.pullback_ideal_order S q j)) [] 0 (SchemeGeometry_3.pullback_ideal_order S q j) := by
        rw [SchemeGeometry_3.pullback_order_succ_of_ne_top S q j h_mem_2158 h_loc_9472]
        exact SchemeAlgebra.boundary_specialization_induction_step hinv T (fun S₀ _ i => A i S₀)
          (SchemeGeometry_3.pullback_scheme_with_ideal S q) (SchemeGeometry_3.pullback_ideal_order S q j)
      rw [h_loc_3490, h_loc_23207]
      exact ⟨ideal_locus_dimension_induction.pullback_boundary_comparison (P := P) (A := A) (polar_bilinear_form := polar_bilinear_form) (j := j) (S := S)
        (q := q) (s := SchemeModification.transformed_ideal_tower_1 hinv T A S j)
        (s' := SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
          (SchemeGeometry_3.pullback_ideal_order S q j))
        (IsHypersurfacePresentation := D) (h_loc_16636 := h_loc_16636) (h_finite_37 := h_finite_37) (hinv := hinv) (T := T)
        (h_loc_6437 := h_loc_6437) (hspec := hspec j) (h_loc_12067 := hspec (SchemeGeometry_3.pullback_ideal_order S q j))
        (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_loc_12522 := h_loc_12522)
        (hj := h_mem_2158) (h_loc_9472 := h_loc_9472) (h_loc_16544 := h_loc_16544) (hVU := hVU) (h_loc_15150 := h_loc_15150) (hVU' := hVU')
        (h_loc_19050 := h_loc_19050) (h_loc_12345 := h_loc_12345)⟩

def shifted_boundary_rule
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (polar_bilinear_form : scheme_parameter_type.{u})
    (hspec : ∀ i : ℕ, BoundaryBaseChangeCompatibility P i (A i) polar_bilinear_form)
    (hshift : IdealSheafShiftPrinciple P A)
    (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim)
    (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (h_le_52 : (SchemeGeometry_3.pullback_scheme_with_ideal S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    ReindexedSchemeTowerMap q
      (SchemeModification.transformed_ideal_tower_1 hinv T A (SchemeGeometry_3.pullback_scheme_with_ideal S q)
        (SchemeGeometry_3.pullback_ideal_order S q j)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeModification.transformed_ideal_tower_1 hinv T A S j).boundary_tower_of_maximal.toBlowupSequence_1 :=
  (specialization_of_shift P hmono A polar_bilinear_form hspec hshift h_loc_6437 hinv T h_le_7061 S q hV hO h_loc_13833 hV' h_le_52
    j hj).some

end SchemeGeometry_3

end SchemeGeometry_7

end
