module
public import P.InjectiveMapAffinePoint_M71264

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

noncomputable def map_affine_points_1 (h : W.map f = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst h
  exact map_affine_points_2 f

theorem map_affine_points_some_1 (h : W.map f = W') {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular (f x) (f y), map_affine_points_1 f h (.some x y hxy) = .some _ _ h' := by
  subst h
  exact ⟨_, rfl⟩

theorem map_affine_points_injective (h : W.map f = W') : Function.Injective (map_affine_points_1 f h) := by
  subst h
  exact injective_map_affine_point f

end Corollaries_1
