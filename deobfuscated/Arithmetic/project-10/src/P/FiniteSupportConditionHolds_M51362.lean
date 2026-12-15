module

public import P.NumberFieldPolynomialBound_M22064

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

variable {R : Type*} [CommSemiring R]

private noncomputable def arithmetic_function_of_prime_powers (g : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

private lemma eq_factorization_prod (g : ℕ → ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    arithmetic_function_of_prime_powers g n = n.factorization.prod g := by
  simp [arithmetic_function_of_prime_powers, hn]

private lemma prime_power_extension_multiplicative (g : ℕ → ℕ → R) :
    (arithmetic_function_of_prime_powers g).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [eq_factorization_prod], ?_⟩
  intro m n hm hn hmn
  rw [eq_factorization_prod g (mul_ne_zero hm hn), eq_factorization_prod g hm,
    eq_factorization_prod g hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem finite_support_condition_holds : sum_divisors_eq_prod_prime_power_sums := by
  intro R _ g hg M hM
  have hF := isMultiplicative_zeta.natCast.mul (prime_power_extension_multiplicative g)
  have hsum : ∀ n ≠ 0, ∑ d ∈ n.divisors, d.factorization.prod g = (ζ * arithmetic_function_of_prime_powers g) n :=
    fun n _ => by
      rw [coe_zeta_mul_apply]
      exact sum_congr rfl fun d hd => (eq_factorization_prod g (Nat.ne_of_gt
        (Nat.pos_of_mem_divisors hd))).symm
  rw [hsum M hM, hF.multiplicative_factorization _ hM, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [← hsum _ (pow_ne_zero _ hp'.ne_zero), Nat.sum_divisors_prime_pow hp']
  simp [hp'.factorization_pow, Finsupp.prod_single_index (hg p)]

end Corollaries_1.ConductorCount_1
