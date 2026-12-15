module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem weierstrass_invariant_scale_1 (d : ℤ) (A B : ℤ) :
    weierstrass_invariant (d ^ 4 * A) (d ^ 6 * B) = d ^ 12 * weierstrass_invariant A B := by
  unfold weierstrass_invariant; ring

private theorem prime_conditions_of_local_count_ne_zero {p : ℕ} {A B : ℤ} (h : local_prime_count p A B ≠ 0) :
    5 ≤ p ∧ (p : ℤ) ∣ weierstrass_invariant A B := by
  unfold local_prime_count at h
  split_ifs at h with h₁ h₂ <;> first | exact absurd rfl h | exact ⟨not_lt.mp h₁, h₂⟩

private theorem local_count_ne_zero_of_dvd_invariant {p : ℕ} {A B : ℤ} (hp : 5 ≤ p)
    (hd : (p : ℤ) ∣ weierstrass_invariant A B) : local_prime_count p A B ≠ 0 := by
  unfold local_prime_count
  split_ifs <;> omega

private theorem scaled_modulus_prime_card_le (hI : finite_prime_condition_8) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : weierstrass_invariant A' B' ≠ 0) :
    (integer_pair_modulus ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')).primeFactors.card ≤
      (d * integer_pair_modulus A' B').primeFactors.card := by
  have h_loc_8654 : weierstrass_invariant ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [weierstrass_invariant_scale_1]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega))) hD
  have hN : integer_pair_modulus A' B' ≠ 0 := by
    intro h
    have := (hI A' B' hD).1
    rw [h, zero_mul] at this
    exact hD (Int.natAbs_eq_zero.mp this.symm)
  apply Finset.card_le_card
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : local_prime_count p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [← ((hI _ _ h_loc_8654).2 p hpp).2.2.1]
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨h5, hdvd⟩ := prime_conditions_of_local_count_ne_zero hfac
  rw [weierstrass_invariant_scale_1] at hdvd
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, mul_ne_zero (by omega) hN⟩
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h | h
  · exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow h)) _
  · refine dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos ?_) _
    rw [((hI A' B' hD).2 p hpp).2.2.1]
    exact local_count_ne_zero_of_dvd_invariant h5 h

theorem prime_support_estimate_3 : prime_product_estimate := by
  intro hS hT hI f X Y hX hY A B ⟨hD, n, h_loc_13118, h_loc_25190, hle⟩
  obtain ⟨d, A', B', hd, rfl, rfl, h_loc_10644⟩ := hS A B hD
  have hD' : weierstrass_invariant A' B' ≠ 0 := by
    rw [weierstrass_invariant_scale_1] at hD; exact right_ne_zero_of_mul hD
  have hn : 1 ≤ n := by exact_mod_cast (hY.trans_lt h_loc_13118).le
  obtain ⟨hdvd, eval_weighted_homogeneous_smul_1⟩ := hT f d A' B' hd h_loc_10644 hD' n hn h_loc_25190
  obtain ⟨h_loc_8441, -⟩ := hI A' B' hD'
  set N := integer_pair_modulus A' B'
  set J := integer_pair_bound A' B'
  have blo_104 : 0 < J := Nat.pos_of_ne_zero fun h => hD' <| Int.natAbs_eq_zero.mp <| by
    rw [← h_loc_8441, h, mul_zero]
  have habs : ((|weierstrass_invariant ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')| : ℤ) : ℝ) =
      (d : ℝ) ^ 12 * N * J := by
    rw [weierstrass_invariant_scale_1, abs_mul, abs_pow, Nat.abs_cast, ← Int.natCast_natAbs, ← h_loc_8441]
    push_cast; ring
  refine ⟨d, A', B', hd, rfl, rfl, h_loc_10644, hD', ?_, ?_, scaled_modulus_prime_card_le hI hd hD'⟩
  · have hJX : (d : ℝ) ^ 12 * N * J ≤ X * J := by
      rw [← habs, mul_comm X]
      exact hle.trans (mul_le_mul_of_nonneg_right eval_weighted_homogeneous_smul_1 (by linarith))
    exact le_of_mul_le_mul_right hJX (by exact_mod_cast blo_104)
  · have := Nat.le_of_dvd (by positivity) hdvd
    calc Y < n := h_loc_13118
      _ ≤ 36 * (d : ℝ) * (J : ℝ) ^ 3 := by exact_mod_cast this

end Corollaries_1.ConductorCount_1
