module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

namespace w_arith.Roth_1
open MvPolynomial

theorem prime_sum_eq_zero_of_support {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : ridout_prime_weight S m = 0 := by
  unfold ridout_prime_weight
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]

theorem admissible_polynomial_bound_of_admissible_bound : weight_filtration_condition := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm szp_100
  by_cases hlt : Real.log (adic_lifting_index x y) < (C n d t : ℝ) * (1 + Real.log (CompatibleTorsionAction F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [prime_sum_eq_zero_of_support szp_100, zero_add] at hB
    exact hB

end w_arith.Roth_1
