import Mathlib
import R.ExistsAffineOpenNeighborhood_M21671
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.SchemeOverField_M99152

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeAlgebra

theorem surjective_of_finite_local_ideals (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (h : ∃ D : SchemeGeometry_1.FiniteLocalIdeals T,
      SchemeGeometry_1.AffineIdealCover T D wed_100.membership_eq (gap_basis_ideal T wed_100) (boundary_length_1 T)) :
    Surjective (normalized_scheme_projection T wed_100) := by
  have hc := (gap_basis_ideal_compatibility T wed_100 h).covers
  rw [local_ideals_open_family]
  exact surjective_open_family_morphism T.scheme (finite_local_ideals_1 T wed_100).domains_open hc

end SchemeAlgebra

end SchemeGeometry_7
