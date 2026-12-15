module

public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

private lemma integer_prime_index_mul_three_le (hmul : ∀ m n : ℕ, naturalRadical_1 (m * n) ≤ naturalRadical_1 m * naturalRadical_1 n) (x y w : ℤ) :
    integer_prime_index (x * y * w) ≤ integer_prime_index x * integer_prime_index y * integer_prime_index w := by
  simp only [integer_prime_index, Int.natAbs_mul]
  exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))

private lemma factorial_sum_prime_index_bound (h_loc_1568 : prime_polynomial_condition_2) (hprim : radical_le_four_pow_condition) {z r c : ℤ}
    {d n : ℕ} (hd : 1 ≤ d) (hz : z ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (h : z ^ d + r = c * (n.factorial : ℤ)) :
    Int.gcd (z ^ d) r * integer_prime_index (z ^ d / (Int.gcd (z ^ d) r : ℤ) * (r / (Int.gcd (z ^ d) r : ℤ)) *
      (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) ≤
        z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := by
  obtain ⟨hmul, ten_101, hle, hmono⟩ := h_loc_1568
  have hga : (Int.gcd (z ^ d) r : ℤ) ∣ z ^ d := Int.gcd_dvd_left ..
  have hgb : (Int.gcd (z ^ d) r : ℤ) ∣ r := Int.gcd_dvd_right ..
  have mem_bot_of_is_algebraic : (Int.gcd (z ^ d) r : ℤ) ∣ -(c * (n.factorial : ℤ)) := by
    rw [dvd_neg, ← h]
    exact dvd_add hga hgb
  have uniform_point_valuation_bound : -(c * (n.factorial : ℤ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero))
  have h₁ : integer_prime_index (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ z.natAbs :=
    calc integer_prime_index (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ integer_prime_index (z ^ d) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd hga)) (by simp [hz])
      _ = naturalRadical_1 z.natAbs := by rw [integer_prime_index, Int.natAbs_pow, ten_101 _ _ hd]
      _ ≤ z.natAbs := hle _ (Int.natAbs_pos.mpr hz)
  have h₂ : Int.gcd (z ^ d) r * integer_prime_index (r / (Int.gcd (z ^ d) r : ℤ)) ≤ r.natAbs := by
    have hq : r / (Int.gcd (z ^ d) r : ℤ) ≠ 0 := by
      intro h0
      exact hr (by rw [← Int.mul_ediv_cancel' hgb, h0, mul_zero])
    calc Int.gcd (z ^ d) r * integer_prime_index (r / (Int.gcd (z ^ d) r : ℤ))
        ≤ Int.gcd (z ^ d) r * (r / (Int.gcd (z ^ d) r : ℤ)).natAbs :=
          Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hq))
      _ = r.natAbs := by
          conv_rhs => rw [← Int.mul_ediv_cancel' hgb]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h₃ : integer_prime_index (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) ≤ c.natAbs * 4 ^ n :=
    calc integer_prime_index (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))
        ≤ integer_prime_index (-(c * (n.factorial : ℤ))) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd mem_bot_of_is_algebraic)) (by simpa using uniform_point_valuation_bound)
      _ ≤ naturalRadical_1 c.natAbs * naturalRadical_1 n.factorial := by
          simpa [integer_prime_index, Int.natAbs_mul] using hmul c.natAbs n.factorial
      _ ≤ c.natAbs * 4 ^ n :=
          Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr hc))
            (hprim _ _ n.factorial_ne_zero fun p hp hpd => (hp.dvd_factorial).mp hpd)
  calc Int.gcd (z ^ d) r * integer_prime_index (z ^ d / (Int.gcd (z ^ d) r : ℤ) *
        (r / (Int.gcd (z ^ d) r : ℤ)) * (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)))
      ≤ Int.gcd (z ^ d) r * (integer_prime_index (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          integer_prime_index (r / (Int.gcd (z ^ d) r : ℤ)) *
          integer_prime_index (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) :=
        Nat.mul_le_mul_left _ (integer_prime_index_mul_three_le hmul _ _ _)
    _ = integer_prime_index (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          (Int.gcd (z ^ d) r * integer_prime_index (r / (Int.gcd (z ^ d) r : ℤ))) *
          integer_prime_index (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) := by ring
    _ ≤ z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

private lemma absorb_factor_into_rpow_1 {ε K M g R X : ℝ} (hε : 0 < ε) (hM : 0 < M) (hg : 1 ≤ g)
    (hR : 0 ≤ R) (hX : g * R ≤ X) (h : M ≤ K * g * R ^ (1 + ε)) : M ≤ K * X ^ (1 + ε) := by
  have hb : g * R ^ (1 + ε) ≤ X ^ (1 + ε) :=
    calc g * R ^ (1 + ε) ≤ g ^ (1 + ε) * R ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hg (by linarith)) (by positivity)
      _ = (g * R) ^ (1 + ε) := (Real.mul_rpow (by positivity) hR).symm
      _ ≤ X ^ (1 + ε) := Real.rpow_le_rpow (by positivity) hX (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le (by positivity : 0 ≤ g * R ^ (1 + ε))
    rw [← mul_assoc] at this
    linarith
  calc M ≤ K * (g * R ^ (1 + ε)) := by rwa [← mul_assoc]
    _ ≤ K * X ^ (1 + ε) := mul_le_mul_of_nonneg_left hb hK

theorem prime_count_uniformity_holds : prime_count_uniformity := by
  intro h_loc_1568 hprim ε K hε hK z r c d n hd hz hr hc h
  have key := hK (z ^ d) r (-(c * (n.factorial : ℤ))) (by rw [← h]; ring) (pow_ne_zero _ hz) hr
    (neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero)))
  have h_diff_64 : |(z : ℝ)| ^ d ≤ ((max |z ^ d| (max |r| |-(c * (n.factorial : ℤ))|) : ℤ) : ℝ) := by
    rw [← abs_pow]
    exact_mod_cast le_max_left _ _
  have log_height_nat_cast_le_finrank_mul := (Nat.cast_le (α := ℝ)).mpr (factorial_sum_prime_index_bound h_loc_1568 hprim hd hz hr hc h)
  push_cast [Nat.cast_natAbs, Int.cast_abs] at log_height_nat_cast_le_finrank_mul
  refine absorb_factor_into_rpow_1 hε (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) _) ?_
    (Nat.cast_nonneg _) (log_height_nat_cast_le_finrank_mul.trans_eq (by ring)) (h_diff_64.trans key)
  exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hr

end Corollaries_1
