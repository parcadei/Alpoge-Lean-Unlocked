module
public import P.IsScalarMatrix_M39924
public import P.RootRelationSubgroup_M82107
public import P.WeierstrassUniformizationPoint_M37826
public import P.MapAffinePointsSome_M50243

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def matrix_factor (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℂ :=
  (X.det : ℂ) / ((X 1 0 : ℂ) * τ + X 1 1)

end Corollaries_1.SubspaceDegree
