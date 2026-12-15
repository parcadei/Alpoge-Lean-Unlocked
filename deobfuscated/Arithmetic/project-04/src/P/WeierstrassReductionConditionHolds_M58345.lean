module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

theorem weierstrass_reduction_condition_holds_5 : torsion_invariant_map_compatibility := by
  classical
  intro F K K' _ _ _ _ _ W f p T
  have hc (x : K) : twoCubic_1 (W.baseChange K') (f x) = f (twoCubic_1 (W.baseChange K) x) := by
    simp [twoCubic_1, baseChange, map_ofNat]
  have hx (P : (W.baseChange K).toAffine.Point) :
      (Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
    cases P
    exacts [(map_one f).symm, rfl]
  have hk (k : ℕ) : twoCubic_1 (W.baseChange K') ((k • Affine.Point.map (W' := W) f T).xRep 0) =
      f (twoCubic_1 (W.baseChange K) ((k • T).xRep 0)) := by
    rw [← map_nsmul, hx, hc]
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by simp [baseChange]
  simp only [torsion_point_invariant, map_div₀, map_pow, map_prod, hk, hΔ]

end Corollaries_1
