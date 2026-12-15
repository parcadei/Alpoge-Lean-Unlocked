import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryIdealFactorization_M28420
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeIdealProperty_M25903
import R.SmoothPushforward_M01475
import R.TowerAmbientEmbedding_M28606
import R.EventuallySiegelFamilyEstimate_M47355

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem noetherian_scheme_condition : noetherian_of_ideal_morphism_condition.{u} := by
  repeat intro _
  rename_i h
  exact noetherian_of_ideal_morphism h

def scheme_data_of_resolution (hres : scheme_resolution_property_3.{u}) : SpecializationInduction.{u} where
  scheme_ideal_index_condition := fun T alg j =>
    SchemeGeometry.con_101 hres noetherian_scheme_condition T alg j
  scheme_condition_12 := fun T rc => specialization_of_locus_invariance ideal_locus_invariance T rc
  scheme_with_ideal_condition := fun T rc => SchemeGeometry_1.recursive_specialization ideal_locus_invariance T rc

def resolution_of_local_data_1 (hres : scheme_resolution_property_3.{u})
    (h_loc_1568 : blowup_sequence_condition_1.{u}) : scheme_data_type.{u} :=
  (scheme_data_of_resolution hres).scheme_data_of_specialization h_loc_1568

theorem smooth_pushforward_of_resolution (hres : scheme_resolution_property_3.{u})
    (hB : (scheme_data_of_resolution hres).SchemeInductionHypotheses) (h_loc_1568 : blowup_sequence_condition_1.{u})
    (h_loc_6245 : specialization_induction_condition.{u} (scheme_data_of_resolution hres)) :
    SmoothPushforward (resolution_of_local_data_1 hres h_loc_1568) :=
  SpecializationInduction.smooth_pushforward_of_induction (scheme_data_of_resolution hres) hB h_loc_1568 h_loc_6245

end SchemeGeometry_7

end
