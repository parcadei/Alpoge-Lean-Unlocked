module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private lemma fib_linear_combination (m : ℕ) :
    2 * (Nat.fib (m + 2) : ℤ) - Nat.fib (m + 1) = ((Nat.fib (m + 1) + 2 * Nat.fib m : ℕ) : ℤ) := by
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma radical_scaled_square_le (h_loc_1568 : prime_polynomial_condition_2) {L F : ℕ} (hL : 0 < L) :
    naturalRadical_1 ((L * F * 2) ^ 2 * 5) ≤ 10 * L * naturalRadical_1 F := by
  obtain ⟨hmul, ten_101, hle, -⟩ := h_loc_1568
  calc naturalRadical_1 ((L * F * 2) ^ 2 * 5) ≤ naturalRadical_1 ((L * F * 2) ^ 2) * naturalRadical_1 5 := hmul _ _
    _ = naturalRadical_1 (L * F * 2) * naturalRadical_1 5 := by rw [ten_101 _ 2 two_pos]
    _ ≤ naturalRadical_1 L * naturalRadical_1 F * naturalRadical_1 2 * naturalRadical_1 5 := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ L * naturalRadical_1 F * 2 * 5 := by
        gcongr
        exacts [hle L hL, hle 2 two_pos, hle 5 (by norm_num)]
    _ = 10 * L * naturalRadical_1 F := by ring

theorem prime_power_estimate : polynomial_density_condition := by
  intro h_loc_1568 h_arg_1366 ε K hε hK n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set F := Nat.fib (m + 1)
  set L := Nat.fib (m + 1) + 2 * Nat.fib m
  have hF : 0 < F := Nat.fib_pos.2 (Nat.succ_pos m)
  have hL : 0 < L := by omega
  have period_coordinates_2 : L ≤ 3 * F := by
    have := Nat.fib_le_fib_succ (n := m)
    omega
  have local_valuation_transfer_of_variable_family : (L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2) + -(4 * (-1) ^ (m + 1)) = 0 := by
    have := h_arg_1366 (m + 1)
    rw [fib_linear_combination] at this
    linear_combination this
  have hb : -(5 * (F : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hc : -(4 * (-1 : ℤ) ^ (m + 1)) ≠ 0 := by simp
  have hbound := hK _ _ _ local_valuation_transfer_of_variable_family (by positivity) hb hc
  set g := Int.gcd ((L : ℤ) ^ 2) (-(5 * (F : ℤ) ^ 2))
  have mem_bot_of_is_algebraic : (g : ℤ) ∣ -(4 * (-1) ^ (m + 1)) := by
    have : -(4 * (-1 : ℤ) ^ (m + 1)) = -((L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2)) := by linarith
    rw [this]
    exact (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)).neg_right
  have h_le_4488 : g ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 mem_bot_of_is_algebraic)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  set q := (L : ℤ) ^ 2 / g * (-(5 * (F : ℤ) ^ 2) / g) * (-(4 * (-1) ^ (m + 1)) / g)
  have hrq : integer_prime_index q ≤ 30 * F * naturalRadical_1 F := by
    have hq : q ∣ (((L * F * 2) ^ 2 * 5 : ℕ) : ℤ) * (-1) ^ (m + 1) := by
      have ha : (g : ℤ) ∣ (L : ℤ) ^ 2 := Int.gcd_dvd_left _ _
      have hb' : (g : ℤ) ∣ -(5 * (F : ℤ) ^ 2) := Int.gcd_dvd_right _ _
      have h := mul_dvd_mul (mul_dvd_mul (Int.ediv_dvd_of_dvd ha) (Int.ediv_dvd_of_dvd hb'))
        (Int.ediv_dvd_of_dvd mem_bot_of_is_algebraic)
      convert h using 1
      push_cast
      ring
    have h_loc_10654 : q.natAbs ∣ (L * F * 2) ^ 2 * 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hq
    calc integer_prime_index q = naturalRadical_1 q.natAbs := rfl
      _ ≤ naturalRadical_1 ((L * F * 2) ^ 2 * 5) := h_loc_1568.2.2.2 _ _ h_loc_10654 (by positivity)
      _ ≤ 10 * L * naturalRadical_1 F := radical_scaled_square_le h_loc_1568 hL
      _ ≤ 10 * (3 * F) * naturalRadical_1 F := by gcongr
      _ = 30 * F * naturalRadical_1 F := by ring
  have hmax : (((F : ℤ) ^ 2 : ℤ) : ℝ) ≤
      ((max |(L : ℤ) ^ 2| (max |-(5 * (F : ℤ) ^ 2)| |-(4 * (-1 : ℤ) ^ (m + 1))|) : ℤ) : ℝ) := by
    refine Int.cast_le.2 (le_max_of_le_right (le_max_of_le_left ?_))
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * g * (integer_prime_index q : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (by positivity)
    have : (0 : ℝ) < (((F : ℤ) ^ 2 : ℤ) : ℝ) := by positivity
    linarith
  calc (F : ℝ) ^ 2 = (((F : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ K * g * (integer_prime_index q : ℝ) ^ (1 + ε) := hmax.trans hbound
    _ ≤ K * 4 * ((30 * F * naturalRadical_1 F : ℕ) : ℝ) ^ (1 + ε) := by
        gcongr
        exact_mod_cast h_le_4488
    _ = 4 * K * (30 * (F : ℝ) * naturalRadical_1 F) ^ (1 + ε) := by push_cast; ring

end Corollaries_1
