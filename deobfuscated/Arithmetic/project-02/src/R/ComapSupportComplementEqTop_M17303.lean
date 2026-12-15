import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsAlgebraicallyClosedLift_M27521
import R.SchemeResolutionProperty_M25534

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

theorem comap_support_complement_eq_top {X : Scheme.{u}} (Z : X.IdealSheafData) :
    Z.comap (Scheme.Opens.ι Z.support.compl) = ⊤ := by
  refine comap_eq_top_of_avoids_support_1 _ Z fun x => ?_
  show x.1 ∉ Z.support
  exact x.2

theorem scheme_resolution_property_2 : ideal_transform_property.{u} := by
  intro X X' π Z h
  have h1 := h.exists_algebraically_closed_lift Z.support.compl
  rw [comap_support_complement_eq_top Z] at h1
  exact h1.is_iso_of_top_ideal

end SchemeGeometry_7
