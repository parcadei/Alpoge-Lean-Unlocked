module
public import P.RationalFiberCardBound_M40494

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private lemma abs_invariant_le_pair_scale (A B : ℤ) : (weierstrass_invariant A B).natAbs ≤ 31 * integer_pair_scale A B := by
  have hA : A.natAbs ^ 3 ≤ integer_pair_scale A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ integer_pair_scale A B := le_max_right _ _
  calc (weierstrass_invariant A B).natAbs ≤ (4 * A ^ 3).natAbs + (27 * B ^ 2).natAbs := Int.natAbs_add_le _ _
    _ = 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 31 * integer_pair_scale A B := by omega

private lemma rat_height_div_le_max (p q : ℤ) (hq : q ≠ 0) :
    max ((p : ℚ) / q).num.natAbs ((p : ℚ) / q).den ≤ max p.natAbs q.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using this)

theorem rational_integer_computability : finite_computation_condition := by
  intro A B hD
  have hA : A.natAbs ^ 3 ≤ integer_pair_scale A B := le_max_left _ _
  have hnum : (6912 * A ^ 3).natAbs = 6912 * A.natAbs ^ 3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine (rat_height_div_le_max _ _ hD).trans (max_le ?_ ?_)
  · omega
  · have := abs_invariant_le_pair_scale A B
    omega

end Corollaries_1.PrimeWeights_3
