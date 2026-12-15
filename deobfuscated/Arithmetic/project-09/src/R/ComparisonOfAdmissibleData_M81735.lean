import Mathlib
import R.LeftIndicesEqImage_M32521
import R.SchemeHypothesis_M88821
import R.InclusionCompProjectionLeft_M08767
import R.SmoothIdealComparison_M32081
import R.AffineCoordinateMap_M56705
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M20159

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem scheme_comparison : resolution_hypothesis.{u} := by
  intro k _ X X' q _ τ _ c h
  exact exists_local_coordinate_map q τ c h

theorem finite_field_condition_of_scheme (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    boundary_resolution_hypothesis.{u} := by
  intro k _ n m
  exact ⟨left_inclusion_codimension eval2_smul_of_is_homogeneous k n m, relative_dimension_snd_section eval2_smul_of_is_homogeneous k n m⟩

theorem comparison_of_admissible_data (NaturalScalarFamilyCondition : scheme_data_type.{u})
    (hAlg : SmoothPushforward NaturalScalarFamilyCondition) (hw : scheme_admissible NaturalScalarFamilyCondition) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (hcmp : scheme_tower_condition_1.{u}) :
    (scheme_of_admissible_data NaturalScalarFamilyCondition hw).resolution_induction_condition :=
  admissible_polynomial_scheme_spec NaturalScalarFamilyCondition hAlg hw eval2_smul_of_is_homogeneous hcmp
    scheme_comparison (finite_field_condition_of_scheme eval2_smul_of_is_homogeneous)

end SchemeGeometry_7

end
