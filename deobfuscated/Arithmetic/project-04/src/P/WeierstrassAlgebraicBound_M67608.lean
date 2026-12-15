module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

theorem weierstrass_algebraic_bound : weierstrass_global_hypothesis := by
  classical
  intro h_arg_6218 h_loc_1864 L _ _ W p T hΔ hp hp3 hT
  let f := Algebra.ofId L (AlgebraicClosure L)
  have hT' : addOrderOf (Affine.Point.map (W' := W) f T) = p :=
    (addOrderOf_injective _ (Affine.Point.map_injective (W' := W) f) T).trans hT
  exact h_loc_1864 L W p _ (torsion_point_invariant W p T) hΔ hp hp3 hT' (h_arg_6218 L L _ W f p T).symm

end Corollaries_1
