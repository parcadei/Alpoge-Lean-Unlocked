module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem modular_pair_count_eq_factorization {p : ℕ} (hp : p.Prime) (A B : ℤ) :
    modular_pair_count p A B = (weierstrass_invariant A B).natAbs.factorization p := by
  rw [modular_pair_count, padicValInt, Nat.factorization_def _ hp]

private theorem prime_pow_dvd_iff_le_modular_pair_count {A B : ℤ} {p : ℕ} (hp : p.Prime) (hD : weierstrass_invariant A B ≠ 0)
    (k : ℕ) : (p : ℤ) ^ k ∣ weierstrass_invariant A B ↔ k ≤ modular_pair_count p A B := by
  rw [modular_pair_count_eq_factorization hp, ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hD),
    ← Int.natCast_dvd, Nat.cast_pow]

private theorem dvd_constant_of_dvd_invariant {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ weierstrass_invariant A B) : (p : ℤ) ∣ B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_loc_5807 : (p : ℤ) ∣ 27 * B ^ 2 := by
    simpa [weierstrass_invariant] using dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)
  rcases hpz.dvd_or_dvd h_loc_5807 with h | h
  · have h_loc_8971 : p ∣ 3 ^ 3 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_loc_8971)
    omega
  · exact hpz.dvd_of_dvd_pow h

private theorem local_prime_count_le_modular_pair_count {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : weierstrass_invariant A B ≠ 0) : local_prime_count p A B ≤ modular_pair_count p A B := by
  unfold local_prime_count
  split_ifs with h5 h_loc_2611 hA
  · exact Nat.zero_le _
  · rw [← prime_pow_dvd_iff_le_modular_pair_count hp hD]
    have hB := dvd_constant_of_dvd_invariant hp (not_lt.mp h5) hA h_loc_2611
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by norm_num)).trans
      (pow_dvd_pow_of_dvd hA 3)) 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)
  · rwa [← prime_pow_dvd_iff_le_modular_pair_count hp hD, pow_one]
  · exact Nat.zero_le _

private theorem pair_modulus_factorization {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : weierstrass_invariant A B ≠ 0) :
    (integer_pair_modulus A B).factorization p = local_prime_count p A B := by
  have hN : (weierstrass_invariant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have ten_101 (q : ℕ) : (if (q : ℤ) ∣ A then q ^ 2 else q) = q ^ (if (q : ℤ) ∣ A then 2 else 1) := by
    split_ifs <;> simp
  have hprime {q : ℕ} (hq : q ∈ (weierstrass_invariant A B).natAbs.primeFactors.filter (5 ≤ ·)) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [integer_pair_modulus, Finset.prod_congr rfl fun q _ => ten_101 q,
    Nat.factorization_prod fun q hq => pow_ne_zero _ (hprime hq).ne_zero, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun q hq => by rw [(hprime hq).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']
  simp only [local_prime_count, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hN, not_false_eq_true,
    and_true, Int.natCast_dvd, hp, true_and]
  by_cases h5 : p < 5
  · have h_le_825 : ¬ 5 ≤ p := by omega
    simp [h5, h_le_825]
  · simp [h5, not_lt.mp h5]

private theorem pair_modulus_dvd_abs_invariant {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) :
    integer_pair_modulus A B ∣ (weierstrass_invariant A B).natAbs := by
  have hN' : integer_pair_modulus A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
      split_ifs <;> positivity
  refine (Nat.factorization_le_iff_dvd hN' (Int.natAbs_ne_zero.mpr hD)).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [pair_modulus_factorization hp hD, ← modular_pair_count_eq_factorization hp]
    exact local_prime_count_le_modular_pair_count hp hD
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem prime_cube_dvd_sq_iff {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ^ 3 ∣ m ^ 2 ↔ p ^ 2 ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm), hp.pow_dvd_iff_le_factorization hm,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem prime_cube_dvd_invariant_iff {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) : (p : ℤ) ^ 3 ∣ weierstrass_invariant A B ↔ (p : ℤ) ^ 2 ∣ B := by
  rw [weierstrass_invariant, dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA 3) 4)]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  have hcop : (p ^ 3).Coprime 27 :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega) |>.pow_right 3)
  rw [← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_mul,
    Int.natAbs_pow, show Int.natAbs 27 = 27 from rfl, hcop.dvd_mul_left,
    prime_cube_dvd_sq_iff hp (Int.natAbs_ne_zero.mpr hB)]

private theorem prime_pair_iff_local_bound {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hD : weierstrass_invariant A B ≠ 0) : prime_pair_condition_2 p A B ↔ 1 ≤ local_prime_bound_1 p A B := by
  have hdvd := prime_pow_dvd_iff_le_modular_pair_count hp hD
  have hnot : ¬ p < 5 := by omega
  simp only [prime_pair_condition_2, local_prime_bound_1, local_prime_count, hnot, false_or, ↓reduceIte]
  by_cases h_loc_2611 : (p : ℤ) ∣ weierstrass_invariant A B
  · have h1 := (hdvd 1).mp (by rwa [pow_one])
    by_cases hA : (p : ℤ) ∣ A
    · have h2 : (p : ℤ) ^ 2 ∣ weierstrass_invariant A B := by
        have := local_prime_count_le_modular_pair_count hp hD
        simp only [local_prime_count, hnot, h_loc_2611, hA, ↓reduceIte] at this
        exact (hdvd 2).mpr this
      simp only [h_loc_2611, hA, ↓reduceIte, h2, true_and, forall_const, ← prime_cube_dvd_invariant_iff hp h5 hA,
        hdvd]
      omega
    · simp only [h_loc_2611, hA, ↓reduceIte, IsEmpty.forall_iff, and_true, hdvd]
      omega
  · have h0 : modular_pair_count p A B = 0 := by
      by_contra h
      have h1 := (hdvd 1).mpr (by omega)
      rw [pow_one] at h1
      exact h_loc_2611 h1
    simp only [h_loc_2611, ↓reduceIte, h0]
    exact iff_of_false (fun h => h_loc_2611 (dvd_of_mul_right_dvd (by simpa [pow_two] using h.1)))
      (by omega)

theorem prime_factorization_property : finite_prime_condition_8 := by
  intro A B hD
  have hdvd := pair_modulus_dvd_abs_invariant hD
  refine ⟨Nat.mul_div_cancel' hdvd, fun p hp => ⟨?_, Nat.sub_add_cancel
    (local_prime_count_le_modular_pair_count hp hD), pair_modulus_factorization hp hD,
    fun h5 => prime_pair_iff_local_bound hp h5 hD⟩⟩
  rw [integer_pair_bound, Nat.factorization_div hdvd, Finsupp.tsub_apply,
    pair_modulus_factorization hp hD, ← modular_pair_count_eq_factorization hp, local_prime_bound_1]

end Corollaries_1.ConductorCount_1
