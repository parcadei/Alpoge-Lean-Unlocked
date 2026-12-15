module
public import P.MatrixFactor_M98314
public import P.FinitePlaceValuationNatCastLeOne_M21746

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem valuation_xi_le_one (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : finite_place_order w (6 * p : L) = 0) (a : F →+* L) (h_loc_11716 : 0 ≤ finite_place_order w (a (jInv_1 W))) (k : Fin 3)
    {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) : w.valuation L (f.ξ a k v) ≤ 1 := by
  have hj : w.valuation L (a (jInv_1 W)) ≤ 1 := by
    unfold finite_place_order at h_loc_11716
    by_cases h0 : w.valuation L (a (jInv_1 W)) = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_loc_11716
      exact h_loc_11716
  exact modular_torsion_coordinate_comparison f.root hw (f.invariant a) hj (f.map_torsion_coordinate_2 a) k wed_100

end Corollaries_1.SubspaceDegree
