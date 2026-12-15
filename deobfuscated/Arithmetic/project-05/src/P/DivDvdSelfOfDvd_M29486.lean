module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

private theorem integer_prime_index_mul_le (h : prime_polynomial_condition_2) (x y : ℤ) :
    integer_prime_index (x * y) ≤ integer_prime_index x * integer_prime_index y := by
  unfold integer_prime_index
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem prime_index_mono_of_dvd (h : prime_polynomial_condition_2) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    integer_prime_index x ≤ integer_prime_index y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem integer_prime_index_le_nat_abs (h : prime_polynomial_condition_2) {x : ℤ} (hx : x ≠ 0) : integer_prime_index x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem integer_prime_index_pow_le (h : prime_polynomial_condition_2) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    integer_prime_index ((a : ℤ) ^ n) ≤ a := by
  unfold integer_prime_index
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem div_dvd_self_of_dvd {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem prime_polynomial_bound_holds : prime_sieve_condition_1 := by
  intro h_loc_1568 ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have ten_101 : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) ten_101 hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have mem_bot_of_is_algebraic : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have h_le_161 : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : integer_prime_index ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * integer_prime_index ((a : ℤ) ^ n + b) := by
    refine (integer_prime_index_mul_le h_loc_1568 _ _).trans (Nat.mul_le_mul ((integer_prime_index_mul_le h_loc_1568 _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (prime_index_mono_of_dvd h_loc_1568 (div_dvd_self_of_dvd hga) ten_101).trans (integer_prime_index_pow_le h_loc_1568 (by omega) n)
    · refine (integer_prime_index_le_nat_abs h_loc_1568 ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (div_dvd_self_of_dvd hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (prime_index_mono_of_dvd h_loc_1568 (div_dvd_self_of_dvd mem_bot_of_is_algebraic) hc).trans_eq ?_
      simp only [integer_prime_index, c, Int.natAbs_neg]
  have h_mem_1178 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← h_mem_1178]; exact_mod_cast h_le_161
  have hR' : (integer_prime_index ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * integer_prime_index ((a : ℤ) ^ n + b) := by
    rw [← h_mem_1178]; exact_mod_cast hR
  have h_loc_13761 : 0 < K := by
    by_contra hK0
    have : K * g * (integer_prime_index ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end Corollaries_1
