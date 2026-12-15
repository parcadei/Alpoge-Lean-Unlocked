import Mathlib
import R.TransitionIsBlowup_M98547
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.BlowupBoundaryTransform_M78106
import R.MemOrderAtLeastLocus_M29553
import R.SchemeIdealPrinciple_M07460
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem ideal_order_le_mult_of_specialization (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) (s : T.UltrafilterSpecialization) :
    ∀ (i : ℕ), i ≤ s.toBlowupSequence_1.length →
      ∀ x : ↥(s.toBlowupSequence_1.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.toBlowupSequence_1.isoZero.hom := inferInstance
      rw [s.eq_zero_of_pderiv_closed, ideal_order_open_immersion]
      exact h_loc_11950 _
  | succ n ih =>
      intro hn x
      have hn' : n < s.toBlowupSequence_1.length := hn
      have h_loc_17198 := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product (n + 1)) :=
        IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSequence_1.extend_by_product (n + 1)) := inferInstance
      have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.boundary_structure_morphism n) :=
        IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle hT s n (le_of_lt hn')
      have h_loc_23664 : boundary_resolution_condition (s.boundary_structure_morphism n) (s.toBlowupSequence_1.center n) (s.boundary n) := by
        rw [IdealBoundarySequence.boundary_structure_map_eq]
        exact s.boundary_open_subscheme_property n hn'
      have hle : s.ideal n ≤ s.toBlowupSequence_1.center n ^ T.mult :=
        ideal_boundary_of_smooth_center (s.boundary_structure_morphism n) (s.toBlowupSequence_1.center n) (s.ideal n)
          (s.boundary n) h_loc_23664 T.mult (s.invariant_boundary_lt_eq n hn')
      have heq : s.ideal (n + 1) =
          controlled_transform (s.toBlowupSequence_1.transition_map n) (s.toBlowupSequence_1.center n)
            (s.ideal n) T.mult (s.toBlowupSequence_1.transition_is_blowup n hn') hle :=
        eq_controlled_transform (s.toBlowupSequence_1.transition_map n) (s.toBlowupSequence_1.center n)
          (s.ideal n) T.mult (s.toBlowupSequence_1.transition_is_blowup n hn') hle
          (s.ideal (n + 1)) (s.boundary_index_lt_1 n hn')
      rw [heq]
      exact boundary_resolution_transform_1 T.base (s.boundary_structure_morphism n)
        (s.toBlowupSequence_1.transition_map n) (s.toBlowupSequence_1.center n) (s.boundary n) h_loc_23664
        (s.toBlowupSequence_1.transition_is_blowup n hn') (s.ideal n) T.mult hle h_loc_17198 x

end SchemeGeometry_7
