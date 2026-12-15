module
public import P.ValuationXiLeOne_M52263

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem inertia_iterate_j_order_bound (f : Frame W p L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : finite_place_order w (6 * p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (h_loc_11716 : 0 ≤ finite_place_order w (a (jInv_1 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (k : Fin 3) {v : Fin 2 → ZMod p}
    (wed_100 : v ≠ 0) :
    w.valuation L (f.ξ ((s : L →+* L).comp a) k (f.S s a *ᵥ v) - f.ξ a k v) < 1 := by
  have h := hs _ (valuation_xi_le_one f w hw a h_loc_11716 k wed_100)
  rwa [f.rep_apply_of_differential_action] at h

end Corollaries_1.SubspaceDegree
