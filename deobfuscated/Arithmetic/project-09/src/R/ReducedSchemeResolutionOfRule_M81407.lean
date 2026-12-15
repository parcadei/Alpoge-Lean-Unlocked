import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.SchemeHypothesis_M88821
import R.TenVariableDegreeInduction_M28136
import R.ExistsAffineOpenNeighborhood_M21671
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem reduced_scheme_resolution_of_rule (R : affine_blowup_sequence_family.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : BlowupSequence_1 Y),
      blowup_sequence_condition R k Y p B → blowup_sequence_condition R k Y p B' → B.isomorphic_blowup_sequences B' := by
  intro k hk matrix_comparison_of_local_data Y p hft hqc h_loc_10644 B B' hB hB'
  obtain ⟨W, q, g, h_loc_19655, h_loc_9872, h_le_5388, h_loc_15488, h_mem_1411, h_arg_13204, hcomp⟩ :=
    exists_reduced_affine_model Y p
  have : AlgebraicGeometry.IsAffine W := h_loc_19655
  have : AlgebraicGeometry.IsReduced W := h_loc_9872
  have : AlgebraicGeometry.LocallyOfFiniteType q := h_le_5388
  have : AlgebraicGeometry.QuasiCompact q := h_loc_15488
  have : AlgebraicGeometry.Etale g := h_mem_1411
  have : AlgebraicGeometry.Surjective g := h_arg_13204
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => h_arg_13204.surj y
  exact (hB W q g hcomp hs).ten_variable_degree_induction (hB' W q g hcomp hs) (BlowupSequence_1.blowup_sequence_compatible_refl _)

end SchemeGeometry_7

end
