module
public import P.EtaleSolution_M71087

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 Real

theorem log_le_radical_factorial_bound {N d : ℕ} (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → padicValNat l N ≤ d * (1 + padicValNat l d.factorial)) :
    log N ≤ d * log (naturalRadical_1 N) + (d : ℝ) ^ 2 * log d := by
  have h_loc_1568 : naturalRadical_1 N ≠ 0 := by
    unfold naturalRadical_1
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : d.factorial ≠ 0 := d.factorial_ne_zero
  have hM : naturalRadical_1 N ^ d * d.factorial ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ h_loc_1568) (pow_ne_zero _ hfac)
  have hdvd : N ∣ naturalRadical_1 N ^ d * d.factorial ^ d := by
    rw [← Nat.factorization_prime_le_iff_dvd hN hM]
    intro l hl
    by_cases h_ne_zero_180 : l ∣ N
    · have h_loc_11223 : l ∣ naturalRadical_1 N :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hl, h_ne_zero_180, hN⟩)
      have h1 : 1 ≤ (naturalRadical_1 N).factorization l :=
        (hl.dvd_iff_one_le_factorization h_loc_1568).mp h_loc_11223
      rw [Nat.factorization_mul (pow_ne_zero _ h_loc_1568) (pow_ne_zero _ hfac), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def N hl, Nat.factorization_def d.factorial hl]
      calc padicValNat l N ≤ d * (1 + padicValNat l d.factorial) := h l hl
        _ ≤ d * (naturalRadical_1 N).factorization l + d * padicValNat l d.factorial := by nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd h_ne_zero_180]
      exact Nat.zero_le _
  have hle : N ≤ naturalRadical_1 N ^ d * d.factorial ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h_loc_5599 : (0 : ℝ) < naturalRadical_1 N := by exact_mod_cast Nat.pos_of_ne_zero h_loc_1568
  have h_loc_15643 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h_loc_13415 : log (d.factorial : ℝ) ≤ d * log d := by
    rw [← Real.log_pow]
    apply Real.log_le_log h_loc_15643
    exact_mod_cast Nat.factorial_le_pow d
  calc log N ≤ log ((naturalRadical_1 N : ℝ) ^ d * (d.factorial : ℝ) ^ d) := by
        apply Real.log_le_log h_le_1119
        exact_mod_cast hle
    _ = d * log (naturalRadical_1 N) + d * log d.factorial := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ d * log (naturalRadical_1 N) + d * (d * log d) := by gcongr
    _ = d * log (naturalRadical_1 N) + (d : ℝ) ^ 2 * log d := by ring

end Corollaries_1.SubspaceDegree
