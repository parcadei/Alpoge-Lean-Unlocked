import Mathlib
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem local_ideal_condition_nil_of_smooth {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    local_ideal_sheaf_condition p ([] : List X.IdealSheafData) x := by
  obtain ⟨U, m, hxU, _, hc⟩ := exists_affine_etale_chart p x
  obtain ⟨c⟩ := hc
  refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

theorem ideal_sheaves_nil_of_smooth_1 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    ideal_sheaves_over_field p ([] : List X.IdealSheafData) := by
  rw [boundary_condition_iff]
  refine ⟨?_, fun x => local_ideal_condition_nil_of_smooth p x⟩
  intro D hD
  simp at hD

end SchemeGeometry_7
