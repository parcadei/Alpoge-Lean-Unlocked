import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.IsBoundaryCompatibleGapBasis_M63390
import R.BoundaryStrataCondition_M87107
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence

theorem BoundaryStrataCondition.boundary_bounds_flat_pullback (h_arg_190 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullback_scheme_with_ideal_over_field Y k' q g).theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), ideal_order_at (A.comap g) y = ideal_order_at A (g y)) :
    BoundaryStrataCondition T Y k' q g := by
  refine ⟨?_, ?_, ?_, h_loc_11950⟩
  · exact fun J 𝒞 h𝒞 pri_108 => h_arg_190.is_open_component_union_pullback T hT Y k' q g hT' J 𝒞 h𝒞 pri_108
  · exact fun J => h_arg_190.flat_pullback_gap_basis_relation T hT Y k' q g hT' J
  · exact fun J => h_arg_190.flat_pullback_gap_basis_comparison T hT Y k' q g hT' J

theorem BoundaryStrataCondition.smooth_pullback_gap_condition (h_arg_190 : BoundaryIntersectionBounds.{u}) (T : SchemeOverField.{u})
    (hT : T.theta_value_entry_nonvanishing) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.structure_morphism_to_spec = q)
    (hT' : (T.pullback_scheme_data Y q g).theta_value_entry_nonvanishing) :
    BoundaryStrataCondition T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
  have com_102 : (T.pullback_scheme_with_ideal_over_field Y T.base q g).theta_value_entry_nonvanishing := by
    rw [SchemeOverField.pullback_same_base]
    exact hT'
  refine BoundaryStrataCondition.boundary_bounds_flat_pullback h_arg_190 T hT Y T.base q g com_102 ?_
  intro A y
  exact ideal_order_at_smooth_comap T.base T.structure_morphism_to_spec g A y

theorem scheme_condition_of_boundary_bounds (h_arg_190 : BoundaryIntersectionBounds.{u}) :
    boundary_order_pullback_condition.{u} := by
  refine boundary_gap_basis_smooth_pullback h_arg_190 ?_
  intro T hT Y q h eval2_smul_of_is_homogeneous hq hT'
  have : AlgebraicGeometry.Smooth h := eval2_smul_of_is_homogeneous
  exact BoundaryStrataCondition.smooth_pullback_gap_condition h_arg_190 T hT.valid Y q h hq hT'.valid

theorem scheme_condition_of_boundary_intersection_bounds (h_arg_190 : BoundaryIntersectionBounds.{u}) :
    scheme_image_condition.{u} :=
  order_bound_criterion (scheme_condition_of_boundary_bounds h_arg_190)

end BlowupSequence

end SchemeGeometry_7

end
