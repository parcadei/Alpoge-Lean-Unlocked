module
public import P.ComplexCurveRelation_M91373
public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical in
noncomputable def weierstrass_uniformization_point (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (weierstrass_uniformization_coordinate W L z) (weierstrass_period_function W L z) then
    .some _ _ h.2
  else 0

noncomputable def map_affine_weierstrass_point {K K' : Type} [Field K] [Field K'] (f : K →+* K')
    {W : WeierstrassCurve K} : W.toAffine.Point → (W.map f).toAffine.Point
  | 0 => 0
  | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).2 h)

end Corollaries_1
