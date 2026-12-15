module
public import P.PrimeEstimateOfTableBound_M18976

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open Polynomial

namespace rising_factorial_coeff_bound

private lemma coeff_mul_linear_bounds {p : ℤ[X]} {M a : ℤ} (ha : 0 ≤ a)
    (hp : ∀ i, 0 ≤ p.coeff i ∧ p.coeff i ≤ M) (i : ℕ) :
    0 ≤ (p * (X + C a)).coeff i ∧ (p * (X + C a)).coeff i ≤ (1 + a) * M := by
  have hM : 0 ≤ M := (hp 0).1.trans (hp 0).2
  rw [mul_add, coeff_add, coeff_mul_C]
  rcases i with _ | i
  · rw [coeff_mul_X_zero, zero_add]
    exact ⟨mul_nonneg (hp 0).1 ha, by nlinarith [(hp 0).1, (hp 0).2]⟩
  · rw [coeff_mul_X]
    exact ⟨add_nonneg (hp i).1 (mul_nonneg (hp (i + 1)).1 ha),
      by nlinarith [(hp i).2, (hp (i + 1)).1, (hp (i + 1)).2]⟩

private lemma etale_eval_mem_minimal_prime (k i : ℕ) :
    0 ≤ (∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i ∧
      (∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i ≤
        ((Nat.factorial (k + 1) : ℕ) : ℤ) := by
  induction k generalizing i with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, coeff_one, zero_add, Nat.factorial_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have h := coeff_mul_linear_bounds (a := (k : ℤ) + 1) (by positivity) ih i
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [Nat.factorial_succ (k + 1)]
    push_cast
    ring

end rising_factorial_coeff_bound

theorem rising_factorial_coeff_le : rising_factorial_coeff_bound := fun k i => by
  obtain ⟨h0, h1⟩ := rising_factorial_coeff_bound.etale_eval_mem_minimal_prime k i
  rwa [abs_of_nonneg h0]

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
