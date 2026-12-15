import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.AffineTargetData_M21731

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure AffineCoordinateMap {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AffineTargetData k Y p) where
  unit_value : ℕ
  dim : ℕ
  toAffine : G.base_scheme ⟶ affine_space k (ULift.{u} (Fin dim))
  bound_eq_refl : 1 ≤ unit_value
  one_le_dim : 1 ≤ dim
  scheme_map_eq : AlgebraicGeometry.IsClosedImmersion toAffine
  scheme_map_identity : toAffine ≫ structure_morphism_2 k (ULift.{u} (Fin dim)) = G.structure_morphism_1
  homogeneous_smul_eq :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u} (Fin dim))) toAffine unit_value

namespace AffineCoordinateMap

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : AffineTargetData k Y p}

instance closed_immersion_to_affine (P : AffineCoordinateMap G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.scheme_map_eq

end AffineCoordinateMap

def scheme_tower_data.resolution_induction_condition (R : scheme_tower_data.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : AffineTargetData k Y p),
    AffineCoordinateMap D → AffineCoordinateMap D' →
    (R k Y p D).isomorphic_blowup_sequences (R k Y p D')

end SchemeGeometry_7

end
