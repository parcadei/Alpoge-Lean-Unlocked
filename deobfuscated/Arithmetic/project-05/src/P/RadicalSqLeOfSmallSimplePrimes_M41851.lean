module
public import P.NatBoundOfNaturalInequalities_M82168

public section

namespace Corollaries_1.PrimeExponentialSum

open AbcStatement_1

private theorem two_pow_le_fib_odd (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Nat.fib (2 * m + 1) ≤ Nat.fib (2 * m + 1 + 1) := Nat.fib_le_fib_succ
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Nat.fib_add_two, pow_succ]
    omega

private theorem radical_sq_le_of_small_simple_primes {m y : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ^ 2 ∣ m → p ≤ y) : naturalRadical_1 m ^ 2 ≤ m * 4 ^ y := by
  set P := Nat.gcd m (primorial y) with hP
  have hP0 : 0 < P := Nat.gcd_pos_of_pos_left _ hm
  have h_loc_12449 : compatible_with_subfield 2 (m * P) := by
    refine ⟨by positivity, fun l hl hlm => ?_⟩
    have hl' : l ∣ m := (hl.dvd_mul.1 hlm).elim id fun h' => h'.trans (Nat.gcd_dvd_left _ _)
    by_cases hsq : l ^ 2 ∣ m
    · exact hsq.mul_right _
    · rw [sq]
      refine mul_dvd_mul hl' (Nat.dvd_gcd hl' (Finset.dvd_prod_of_mem _ ?_))
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (h l hl hl' hsq)), hl⟩
  calc naturalRadical_1 m ^ 2 ≤ naturalRadical_1 (m * P) ^ 2 :=
        Nat.pow_le_pow_left (prime_polynomial_condition_holds_4.2.2.2 _ _ (dvd_mul_right _ _) h_loc_12449.1.ne') 2
    _ ≤ m * P := prime_polynomial_condition_holds_1 2 _ h_loc_12449
    _ ≤ m * 4 ^ y := Nat.mul_le_mul_left m
        ((Nat.gcd_le_right _ (primorial_pos y)).trans (primorial_le_four_pow y))

theorem natural_prime_condition_2 : uniform_prime_polynomial_condition := by
  intro K hK y n hn
  by_contra hcon
  have hF : 0 < Nat.fib n := Nat.fib_pos.2 (by omega)
  have h_loc_1568 := radical_sq_le_of_small_simple_primes (y := y) hF fun p hp h1 h2 => not_lt.1 fun h3 => hcon ⟨p, hp, h3, h1, h2⟩
  have hei_109 : 2 ^ (39 + 4 * Nat.log 2 K + 5 * y) ≤ Nat.fib n :=
    (two_pow_le_fib_odd _).trans (Nat.fib_mono (by omega))
  have h_loc_17422 := hK n (by omega)
  generalize Nat.fib n = F at hF h_loc_1568 hei_109 h_loc_17422
  generalize naturalRadical_1 F = R at h_loc_1568 h_loc_17422
  have abv_100 : (F ^ 2) ^ 6 ≤ (4 * K) ^ 6 * (30 * F * R) ^ 7 := by
    have h1 := pow_le_pow_left₀ (by positivity) h_loc_17422 6
    rw [mul_pow (4 * (K : ℝ)), ← Real.rpow_natCast (_ ^ (1 + 1 / (((5 : ℕ) : ℝ) + 1))),
      ← Real.rpow_mul (by positivity), show (1 + 1 / (((5 : ℕ) : ℝ) + 1)) * ((6 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hK2 : K ≤ 2 ^ (Nat.log 2 K + 1) := (Nat.lt_pow_succ_log_self (by norm_num) K).le
  have h3 : F ^ 21 * F ^ 3 ≤ F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
    calc F ^ 21 * F ^ 3 = ((F ^ 2) ^ 6) ^ 2 := by ring
      _ ≤ ((4 * K) ^ 6 * (30 * F * R) ^ 7) ^ 2 := Nat.pow_le_pow_left abv_100 2
      _ = (4 * K) ^ 12 * 30 ^ 14 * F ^ 14 * (R ^ 2) ^ 7 := by ring
      _ ≤ (4 * 2 ^ (Nat.log 2 K + 1)) ^ 12 * 32 ^ 14 * F ^ 14 * (F * 4 ^ y) ^ 7 := by gcongr; norm_num
      _ = F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
        rw [show (4 : ℕ) ^ y = 2 ^ y * 2 ^ y from mul_pow 2 2 y]
        ring
  have h4 := (Nat.pow_le_pow_left hei_109 3).trans (Nat.le_of_mul_le_mul_left h3 (by positivity))
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by norm_num)] at h4
  omega

end Corollaries_1.PrimeExponentialSum
