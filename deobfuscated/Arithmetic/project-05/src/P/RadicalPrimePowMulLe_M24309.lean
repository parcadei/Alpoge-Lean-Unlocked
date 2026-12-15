module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

private theorem radical_prime_pow_mul_le (hR : prime_polynomial_condition_2) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : naturalRadical_1 (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, ten_101, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [ten_101 p t ht]
    exact hle p hp.pos

theorem prime_logarithmic_estimate : prime_value_growth_condition := by
  intro hR ε K hε hK v w t p wed_100 hw hvw hp hlo_148
  obtain ⟨m, rfl⟩ := hlo_148
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) wed_100 hw hvw rfl
  have h_loc_1568 : naturalRadical_1 (v * (p ^ t * m) * (v + p ^ t * m)) ≤ naturalRadical_1 (v * (v + p ^ t * m)) * (p * m) :=
    calc naturalRadical_1 (v * (p ^ t * m) * (v + p ^ t * m))
        = naturalRadical_1 (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ naturalRadical_1 (v * (v + p ^ t * m)) * naturalRadical_1 (p ^ t * m) := hR.1 _ _
      _ ≤ naturalRadical_1 (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (radical_prime_pow_mul_le hR hp hm)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have height_ratio_le : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (naturalRadical_1 (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [height_ratio_le]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 h_loc_1568).trans_eq (by push_cast; ring)

end Corollaries_1
