import Mathlib
import R.SchemeConstructionAux_M59081
import R.IdealEqTopOfRestrictEqTop_M43768
import R.StageStructureEq_M75610
import R.SmoothOpenInclusion_M64756
import R.SchemeIdealCriterion_M48738
import R.AffineModelFiniteType_M36604
import R.MemSupportComapOfMemSupport_M91582
import R.GeometricFieldCondition_M75363
import R.AffineEmbeddingStageProperty_M43636
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.AffineEmbeddingSchemeProperty_M64085
import R.SchemeCompBaseApply_M79776
import R.SmoothDimensionCompZero_M09003
import R.GeometricIdealCriterion_M79618
import R.ResolutionIffForallReduced_M57058
import R.AppTopCompApply_M09417
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem reduced_affine_finite_type_property (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    admissible_blowup_sequence k Y p (scheme_algebra_data k Y p) := by
  have hiso : scheme_compatibility_condition base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition :=
    scheme_criteria_of_scheme_data base_scheme_2.{u}
      base_scheme_property
  have h_loc_15878 : scheme_invariance_condition base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition :=
    smoothness_criterion base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition
  have h_loc_2613 : scheme_selection_condition base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition geometric_ideal_criterion :=
    scheme_criterion_of_polynomial_ideals
  show admissible_blowup_sequence k Y p
    (local_scheme_construction base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition geometric_ideal_criterion k Y p)
  exact scheme_compatibility_of_smooth base_scheme_2.{u} scheme_ideal_criterion
    polynomial_ideal_criterion_1 geometric_field_condition geometric_ideal_criterion
    (compatibility_of_smooth_pushforward base_scheme_2.{u}
      smooth_pushforward_base scheme_ideal_criterion polynomial_ideal_criterion_1
      geometric_field_condition)
    h_loc_15878
    (scheme_criterion_of_invariance base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition)
    h_loc_2613
    (smooth_locus_condition base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition)
    (scheme_invariance_of_compatibility base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition)
    (scheme_condition_of_iso_smooth base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition hiso h_loc_15878
      geometric_ideal_criterion h_loc_2613)
    (scheme_compatibility_consequence base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition)
    (scheme_invariance_consequence base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition)
    (scheme_hypothesis_consequence base_scheme_2.{u} scheme_ideal_criterion
      polynomial_ideal_criterion_1 geometric_field_condition)
    scheme_ideal_sheaf_criterion scheme_construction_aux k Y p

theorem scheme_section_property :
    scheme_resolution_condition.{u} :=
  scheme_resolution_of_compatibility base_scheme_2.{u}
    scheme_ideal_criterion polynomial_ideal_criterion_1 geometric_field_condition
    smooth_pushforward_base
    base_scheme_admissible
    geometric_ideal_criterion
    scheme_comparison_condition
    reduced_affine_finite_type_property

theorem geometric_criterion_of_scheme_criteria :
    blowup_descent_property.{u} := by
  obtain ⟨R, hR, _, _⟩ := scheme_section_property.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).terminal_tower_map, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end SchemeGeometry_7
