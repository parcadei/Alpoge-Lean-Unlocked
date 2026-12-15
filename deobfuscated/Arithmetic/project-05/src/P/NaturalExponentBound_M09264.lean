module
public import P.PrimeFamilyBound_M61266

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private lemma radical_pow_of_ne_zero {y q : ℕ} (hq : q ≠ 0) : naturalRadical_1 (y ^ q) = naturalRadical_1 y := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_pow y hq]

private lemma radical_le_self_1 {y : ℕ} (hy : y ≠ 0) : naturalRadical_1 y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

private lemma one_le_radical (y : ℕ) : 1 ≤ naturalRadical_1 y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma exponent_lt_add_log_of_pow_le {y q K D : ℕ} (hy : 2 ≤ y) (h : y ^ q ≤ D * y ^ K) :
    q < K + Nat.log 2 D + 1 := by
  have hD : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have h_loc_21959 : 2 ^ (Nat.log 2 D + 1) ≤ y ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hy _
  have hlo_123 : 0 < y ^ K := pow_pos (by omega) K
  have hlt : y ^ q < y ^ (K + Nat.log 2 D + 1) := by
    calc y ^ q ≤ D * y ^ K := h
      _ < y ^ (Nat.log 2 D + 1) * y ^ K :=
          Nat.mul_lt_mul_of_pos_right (hD.trans_le h_loc_21959) hlo_123
      _ = y ^ (K + Nat.log 2 D + 1) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

theorem natural_exponent_bound : effective_prime_set_condition := by
  intro κ C hR g hg k N y q hcop h_loc_10909 hy hN
  rcases Nat.eq_zero_or_pos q with hq | hq
  · omega
  have hy0 : y ≠ 0 := by omega
  have lie_103 : 0 < N := by rw [hN]; exact pow_pos (by omega) q
  have hb := hR g hg k N lie_103 hcop h_loc_10909
  rw [hN, radical_pow_of_ne_zero hq.ne'] at hb
  have h_le_3292 : y ^ q ≤ C g k * naturalRadical_1 y ^ κ g k := by exact_mod_cast hb
  have hle : C g k * naturalRadical_1 y ^ κ g k ≤ max (C g k) 1 * y ^ max (κ g k) 1 :=
    Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_right (one_le_radical y) (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (radical_le_self_1 hy0) _))
  exact (exponent_lt_add_log_of_pow_le hy (h_le_3292.trans hle)).le

end Corollaries_1
