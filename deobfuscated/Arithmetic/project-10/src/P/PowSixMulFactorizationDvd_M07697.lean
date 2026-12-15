module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

private theorem pow_six_mul_factorization_dvd (n p : ℕ) :
    (p : ℤ) ^ (6 * n.factorization p) ∣ (n : ℤ) ^ 6 := by
  have h := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 6
  rw [← pow_mul, mul_comm] at h
  exact_mod_cast h

theorem prime_factor_count_condition : prime_factor_bound_condition := by
  intro hloc f hf n A B A' B' hA hB
  have hfac : ∀ p ∈ n.factorization.support,
      prime_power_residue p (n.factorization p) A B = prime_power_residue p (n.factorization p) A' B' ∧
        (prime_power_residue p (n.factorization p) A B ≠ 0 →
          prime_power_weight f p (n.factorization p) A B = prime_power_weight f p (n.factorization p) A' B') :=
    fun p hp ↦ hloc f hf p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _
      A B A' B' (hA.of_dvd (pow_six_mul_factorization_dvd n p))
      (hB.of_dvd (pow_six_mul_factorization_dvd n p))
  refine ⟨Finsupp.prod_congr fun p hp ↦ (hfac p hp).1, fun hs ↦ ?_⟩
  unfold integer_pair_expression Finsupp.prod at hs
  exact Finsupp.prod_congr fun p hp ↦ (hfac p hp).2 (Finset.prod_ne_zero_iff.mp hs p hp)

end Corollaries_1.ConductorCount_1
