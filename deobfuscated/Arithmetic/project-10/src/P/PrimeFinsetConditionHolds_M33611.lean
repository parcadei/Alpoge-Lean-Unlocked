module
public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

private lemma abs_prime_power_residue_le_one (p e : ℕ) (A B : ℤ) : |prime_power_residue p e A B| ≤ 1 := by
  unfold prime_power_residue
  split_ifs <;> simp

private lemma prime_power_weight_pos (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 0 < p) (e : ℕ) (A B : ℤ) :
    0 < prime_power_weight f p e A B := by
  unfold prime_power_weight
  split_ifs <;> positivity

private lemma prime_power_weight_le_pow (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 1 ≤ p) (e : ℕ) (A B : ℤ) :
    prime_power_weight f p e A B ≤ (p : ℝ) ^ e := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold prime_power_weight
  split_ifs
  · exact one_le_pow₀ hp'
  all_goals
    exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _))

theorem prime_finset_condition_holds : factorization_product_bounds := by
  intro f n A B
  refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [integer_pair_expression, Finsupp.prod, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => abs_prime_power_residue_le_one p _ A B
  · rw [counting_estimate, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_pos fun p hp =>
      prime_power_weight_pos f (Nat.prime_of_mem_primeFactors hp).pos _ A B
  · rw [counting_estimate, Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ n.primeFactors, prime_power_weight f p (n.factorization p) A B
        ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_le_prod₀ (fun p hp => (prime_power_weight_pos f
            (Nat.prime_of_mem_primeFactors hp).pos _ A B).le) fun p hp =>
            prime_power_weight_le_pow f (Nat.prime_of_mem_primeFactors hp).one_lt.le _ A B
      _ = n := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.mp hn)
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact_mod_cast h

end Corollaries_1.ConductorCount_1
