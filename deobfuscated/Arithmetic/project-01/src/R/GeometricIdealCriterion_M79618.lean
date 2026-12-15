import Mathlib
import R.SchemeConstructionAux_M59081
import R.IsNoetherianOfIdealMorphism_M73586
import R.SchemeResolution_M84029
import R.CoordinateEqAppTop_M08729
import R.SmoothIdealComparison_M20924
import R.AffineTargetData_M21731
import R.ExistsValuationPreservingLinearRetract_M55689
import R.IsPushoutCompIso_M10761
import R.CompBaseApply_M60657
import R.ReducedAffineComparison_M91866
import R.IdealSheafLocusRules_M27196
import R.IdealLocusRules_M11020
import R.ClosedIdealEqVanishingIdeal_M54429
import R.TowerOfCentersCompatible_M70229
import R.ContDiffClmApplyOfContDiff_M49707
import R.BoundaryPowerDvdIdeal_M19442
import R.NoetherianSchemeCondition_M87560
import R.InductionHypothesesOfSmoothCenters_M06058
import R.FiniteTypeIdealProperty_M25903
import R.SmoothPushforward_M01475
import R.BlowupSequenceProperty_M78482
import R.StageStructureEq_M75610
import R.SchemeIdealCriterion_M48738
import R.GeometricFieldCondition_M75363
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076
import R.ResolutionIffForallReduced_M57058

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem resolution_induction_hypotheses :
    (scheme_data_of_resolution scheme_resolution.{u}).SchemeInductionHypotheses :=
  induction_hypotheses_of_resolution scheme_resolution

noncomputable abbrev base_scheme_2 : scheme_data_type.{u} :=
  resolution_of_local_data_1 scheme_resolution blowup_sequence_property.{u}

theorem scheme_criteria_of_scheme_data (A : scheme_data_type.{u}) (h : scheme_data_condition.{u} A) :
    scheme_compatibility_condition.{u} A scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ i hi
  exact h k Y self_adjoint_lie_projection_reindex
    (affine_chart_of_local_conditions scheme_ideal_criterion polynomial_ideal_criterion_1
      geometric_field_condition k Y self_adjoint_lie_projection_reindex) i hi

theorem reduced_affine_base_comparison :
    dual_number_valuation_condition.ReducedAffineComparison dual_number_valuation_condition.coordinate_ideal_data.{u} base_scheme_2.{u} := by
  have h : dual_number_valuation_condition.canonical_scheme_ideal_data.{u} = dual_number_valuation_condition.coordinate_ideal_data.{u} := by
    funext X T
    rw [dual_number_valuation_condition.closed_ideal_eq_vanishing_ideal]
    rfl
  have h2 := dual_number_valuation_condition.reduced_affine_comparison base_scheme_2.{u}
  rwa [h] at h2

theorem base_scheme_property :
    scheme_data_condition.{u} base_scheme_2.{u} :=
  dual_number_valuation_condition.reduced_affine_comparison_induction dual_number_valuation_condition.ideal_locus_rules.{u}
    scheme_resolution.{u} resolution_induction_hypotheses blowup_sequence_property.{u}
    reduced_affine_base_comparison.{u}

theorem base_scheme_admissible :
    scheme_admissible base_scheme_2.{u} :=
  admissible_of_scheme_condition base_scheme_2.{u}
    base_scheme_property

theorem geometric_ideal_criterion :
    scheme_invariance_condition_1 base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition :=
  scheme_data_compatibility base_scheme_2.{u} scheme_ideal_criterion
    polynomial_ideal_criterion_1 geometric_field_condition
    (scheme_criteria_of_scheme_data base_scheme_2.{u}
      base_scheme_property)
    (scheme_chart_condition_1 base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition)
    scheme_resolution

theorem smooth_pushforward_base : SmoothPushforward base_scheme_2.{u} :=
  smooth_pushforward_of_resolution scheme_resolution resolution_induction_hypotheses
    blowup_sequence_property
    (scheme_condition_of_induction (scheme_data_of_resolution scheme_resolution) resolution_induction_hypotheses)

noncomputable def scheme_algebra_data : affine_blowup_sequence_family.{u} :=
  local_scheme_construction base_scheme_2.{u} scheme_ideal_criterion
    polynomial_ideal_criterion_1 geometric_field_condition geometric_ideal_criterion

end SchemeGeometry_7
