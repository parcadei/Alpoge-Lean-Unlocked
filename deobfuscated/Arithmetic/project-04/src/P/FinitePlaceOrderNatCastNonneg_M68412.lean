module
public import P.MatrixFactor_M98314

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private theorem finite_place_order_nat_cast_nonneg {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ finite_place_order w (n : L) := by
  unfold finite_place_order
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

theorem finite_place_order_left_eq_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {x y : ℕ} (hy : y ≠ 0) (h : finite_place_order w ((x : L) * y) = 0) : finite_place_order w (x : L) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  · have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
    have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
    have hmul : finite_place_order w ((x : L) * y) = finite_place_order w (x : L) + finite_place_order w (y : L) := by
      unfold finite_place_order
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
        ((Valuation.ne_zero_iff _).2 hy'), neg_add]
    rw [hmul] at h
    have := finite_place_order_nat_cast_nonneg w x
    have := finite_place_order_nat_cast_nonneg w y
    omega

end Corollaries_1.SubspaceDegree
