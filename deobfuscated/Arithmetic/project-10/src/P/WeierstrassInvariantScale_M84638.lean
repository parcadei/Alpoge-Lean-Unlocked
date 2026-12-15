module
public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem weierstrass_invariant_scale_1 (d : ℕ) (A B : ℤ) :
    weierstrass_invariant ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = (d : ℤ) ^ 12 * weierstrass_invariant A B := by
  unfold weierstrass_invariant; ring

private theorem prime_pow_dvd_coprime_pow_mul_iff {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
    (X : ℤ) : (p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X := by
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hcop.dvd_of_dvd_mul_left h

private theorem prime_dvd_pow_mul_iff {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (m : ℕ) (X : ℤ) :
    (p : ℤ) ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ∣ X := by
  simpa using prime_pow_dvd_coprime_pow_mul_iff hp hpd 1 m X

private theorem modular_pair_count_scale {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : weierstrass_invariant A B ≠ 0) :
    modular_pair_count p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = modular_pair_count p A B := by
  have := Fact.mk hp
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpd (dvd_zero p))
  have hnd : ¬ (p : ℤ) ∣ (d : ℤ) ^ 12 := by
    simpa using (prime_dvd_pow_mul_iff hp hpd 12 1).not.mpr (by exact_mod_cast hp.not_dvd_one)
  rw [modular_pair_count, modular_pair_count, weierstrass_invariant_scale_1, padicValInt.mul (pow_ne_zero _ hd) hD,
    padicValInt.eq_zero_of_not_dvd hnd, zero_add]

private theorem local_prime_bound_scale {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : weierstrass_invariant A B ≠ 0) :
    local_prime_bound_1 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = local_prime_bound_1 p A B := by
  simp only [local_prime_bound_1, local_prime_count, modular_pair_count_scale hp hpd hD, weierstrass_invariant_scale_1,
    prime_dvd_pow_mul_iff hp hpd]

private theorem prime_pair_condition_of_scale {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (h : prime_pair_condition_2 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B)) : prime_pair_condition_2 p A B := by
  simpa only [prime_pair_condition_2, weierstrass_invariant_scale_1, prime_dvd_pow_mul_iff hp hpd,
    prime_pow_dvd_coprime_pow_mul_iff hp hpd] using h

private theorem factorization_mul_cube {d J : ℕ} (hd : d ≠ 0) (blo_104 : J ≠ 0) (p : ℕ) :
    (36 * d * J ^ 3).factorization p =
      (36 : ℕ).factorization p + d.factorization p + 3 * J.factorization p := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ blo_104),
    Nat.factorization_mul (by norm_num) hd, Nat.factorization_pow]
  simp

private theorem prime_product_ne_zero_of_invariant (hI : finite_prime_condition_8) {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) :
    integer_pair_bound A B ≠ 0 := by
  intro h
  have h_loc_8441 := (hI A B hD).1
  rw [h, mul_zero, eq_comm, Int.natAbs_eq_zero] at h_loc_8441
  exact hD h_loc_8441

private theorem prime_power_weight_nonneg_1 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) :
    0 ≤ prime_power_weight f p e A B := by
  unfold prime_power_weight
  split_ifs <;> positivity

private theorem discriminant_order_le_conductor_bound (hI : finite_prime_condition_8) (f : ℕ → ℤ → ℤ → ℕ) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : weierstrass_invariant A' B' ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hs : prime_power_residue p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0) :
    e ≤ (36 * d * integer_pair_bound A' B' ^ 3).factorization p ∧
      prime_power_weight f p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤
        (p : ℝ) ^ (integer_pair_bound A' B').factorization p := by
  obtain ⟨h_prime_5, -, -, h_loc_2391⟩ := (hI A' B' hD).2 p hp
  have blo_104 := prime_product_ne_zero_of_invariant hI hD
  have hM := factorization_mul_cube (by omega : d ≠ 0) blo_104 p
  have h_loc_21707 : p < 5 → 2 ≤ (36 : ℕ).factorization p := fun h5 => by
    rw [← hp.pow_dvd_iff_le_factorization (by norm_num)]
    interval_cases p <;> first | (norm_num at hp; done) | norm_num
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.lt_or_ge e 2 with intertwine_transformed_operator | intertwine_transformed_operator
  · obtain rfl : e = 1 := by omega
    have intermediate_field_valuation_condition_holds_3 : prime_pair_condition_2 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
      by_contra h
      simp [prime_power_residue, h] at hs
    refine ⟨?_, by simpa [prime_power_weight] using one_le_pow₀ hp1⟩
    by_cases h5 : p < 5
    · have := h_loc_21707 h5
      omega
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
      omega
    · have := (h_loc_2391 (by omega)).mp (prime_pair_condition_of_scale hp hpd intermediate_field_valuation_condition_holds_3)
      omega
  · have eva_108 : ¬ (e = 0) ∧ ¬ (e = 1) := by omega
    simp only [prime_power_residue, eva_108.1, eva_108.2, ↓reduceIte] at hs
    split_ifs at hs with hc
    · obtain ⟨-, intermediate_field_valuation_condition_holds_3, h_loc_10644, hidx⟩ := hc
      have hpd : ¬ p ∣ d := by
        rintro ⟨k, rfl⟩
        exact h_loc_10644 ⟨Dvd.intro (k ^ 4 * A') (by push_cast; ring),
          Dvd.intro (k ^ 6 * B') (by push_cast; ring)⟩
      rw [local_prime_bound_scale hp hpd hD, ← h_prime_5]         at hidx
      refine ⟨?_, ?_⟩
      · by_cases h5 : p < 5
        · have := h_loc_21707 h5
          omega
        · have := (h_loc_2391 (by omega)).mp (prime_pair_condition_of_scale hp hpd intermediate_field_valuation_condition_holds_3)
          omega
      · simp only [prime_power_weight, show ¬ e < 2        by omega, ↓reduceIte]
        rw [← hidx, Nat.add_sub_cancel]
        exact div_le_self (by positivity) (one_le_pow₀ hp1)
    · exact absurd rfl hs

private theorem prod_factorization_dvd (n : ℕ) {J : ℕ} (blo_104 : J ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ J.factorization p ∣ J := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self blo_104,
    Finsupp.prod_of_support_subset (s := n.primeFactors ∪ J.factorization.support) _
      Finset.subset_union_right _ fun _ _ => pow_zero _]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem prime_support_bound : prime_product_hypothesis := by
  intro hI f d A' B' hd _ hD n hn hs
  have blo_104 := prime_product_ne_zero_of_invariant hI hD
  rw [integer_pair_expression, Finsupp.prod, Nat.support_factorization, Finset.prod_ne_zero_iff] at hs
  have hloc := fun p (hp : p ∈ n.primeFactors) =>
    discriminant_order_le_conductor_bound hI f hd hD (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)) (hs p hp)
  refine ⟨(Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ blo_104))).mp ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hloc p hp).1
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · calc counting_estimate f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')
        = ∏ p ∈ n.primeFactors,
            prime_power_weight f p (n.factorization p) ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
          rw [counting_estimate, Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (integer_pair_bound A' B').factorization p :=
          Finset.prod_le_prod₀ (fun p _ => prime_power_weight_nonneg_1 f _ _ _ _) fun p hp => (hloc p hp).2
      _ ≤ integer_pair_bound A' B' := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero blo_104) (prod_factorization_dvd n blo_104)

end Corollaries_1.ConductorCount_1
