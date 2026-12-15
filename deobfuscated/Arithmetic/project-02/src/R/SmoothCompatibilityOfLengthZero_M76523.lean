import Mathlib
import R.CompBaseApply_M09175
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.LocallyNoetherianTowerObj_M85040
import R.CubicSplittingHeightData_M29989
import R.SmoothOfIsPullback_M58775
import R.ProperCenterCondition_M47130
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeConstructions_1

theorem smooth_compatibility_of_length_zero
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
    (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : BlowupSequence_1 Y) (hn : n.length = 0)
    (hempty : order_at_least_locus (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    compatible_blowup_sequences φ n (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h.valid.smooth
  refine compatible_of_trivial_center_pullbacks φ n
    (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 hn ?_
  intro i hi ψ hψ
  refine comap_eq_top_of_avoids_support_1 ψ ((combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1.center i) ?_
  intro y hy
  have hmem : ((combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1.structure_morphism_to_spec i).base (ψ.base y)
      ∈ order_at_least_locus T.ideal T.mult :=
    SchemeResolution_1.center_maps_to_order_at_least_locus T h.valid (combine_ideal_sheaf_loci hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ order_at_least_locus T.ideal T.mult := by
    have h1 : φ.base y
        = ((combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1.structure_morphism_to_spec i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := order_at_least_locus_comap_smooth T.base T.structure_morphism_to_spec φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem scheme_induction_of_splitting_height
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
    (B : scheme_parameter_type.{u})
    (h_arg_5373 : ProperCenterCondition hinv P A) (h_arg_13912 : SchemeInductionRules hinv P A B)
    (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : BlowupSequence_1 Y) (hn : n.length = 0)
    (hempty : order_at_least_locus (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    compatible_blowup_sequences φ n (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 :=
  smooth_compatibility_of_length_zero hinv P A T h Y φ n hn hempty

end SchemeConstructions_1

end SchemeGeometry_7
