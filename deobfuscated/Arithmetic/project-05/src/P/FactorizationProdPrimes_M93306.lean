module
public import P.PrimePolynomialRealBound_M01450

@[expose] public section

namespace w_arith.FinitePolynomialEstimates

namespace radical_mul_primes_le_abs_prod

theorem radical_factorization_bounds (m q : ℕ) (hm : m ≠ 0) :
    (AbcStatement_1.naturalRadical_1 m).factorization q ≤ 1 ∧ (AbcStatement_1.naturalRadical_1 m).factorization q ≤ m.factorization q := by
  have hsum : (AbcStatement_1.naturalRadical_1 m).factorization q = ∑ p ∈ m.primeFactors, (p.factorization q) := by
    unfold AbcStatement_1.naturalRadical_1
    rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finsupp.finsetSum_apply]
  have h_loc_5629 : ∀ p ∈ m.primeFactors, p.factorization q = if p = q then 1 else 0 := by
    intro p hp
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_congr rfl h_loc_5629, Finset.sum_ite_eq']
  split_ifs with hq
  · exact ⟨le_rfl, (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors hq)⟩
  · exact ⟨zero_le_one, Nat.zero_le _⟩

theorem factorization_prod_primes {J : ℕ} (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime) (q : ℕ) :
    (∏ i, p i).factorization q = ∑ i, if p i = q then 1 else 0 := by
  rw [Nat.factorization_prod (fun i _ => (hp i).ne_zero), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hp i).factorization, Finsupp.single_apply]

theorem twice_prime_count_le_factorization_prod {J : ℕ} (y : Fin J → ℕ) (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime) (hy : ∀ i, y i ≠ 0)
    (hdvd : ∀ i, p i ^ 2 ∣ y i) (q : ℕ) :
    2 * ∑ i, (if p i = q then 1 else 0) ≤ (∏ i, y i).factorization q := by
  rw [Nat.factorization_prod (fun i _ => hy i), Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [mul_one]
    exact ((hp i).pow_dvd_iff_le_factorization (hy i)).1 (hdvd i) |>.trans_eq (by rw [h])
  · exact Nat.zero_le _

theorem radical_mul_primes_dvd_prod {J : ℕ} (y : Fin J → ℕ) (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime)
    (hy : ∀ i, y i ≠ 0) (hdvd : ∀ i, p i ^ 2 ∣ y i) :
    AbcStatement_1.naturalRadical_1 (∏ i, y i) * ∏ i, p i ∣ ∏ i, y i := by
  have hN : ∏ i, y i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hy i
  have hR : AbcStatement_1.naturalRadical_1 (∏ i, y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hP : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hp i).ne_zero
  refine (Nat.factorization_le_iff_dvd (mul_ne_zero hR hP) hN).1 fun q => ?_
  rw [Nat.factorization_mul hR hP, Finsupp.add_apply, factorization_prod_primes p hp q]
  have h1 := radical_factorization_bounds (∏ i, y i) q hN
  have h2 := twice_prime_count_le_factorization_prod y p hp hy hdvd q
  omega

end radical_mul_primes_le_abs_prod

open radical_mul_primes_le_abs_prod in
theorem prime_polynomial_estimate_10 : radical_mul_primes_le_abs_prod := by
  intro J x p hp hx hdvd
  have habs : (∏ i, x i).natAbs = ∏ i, (x i).natAbs := map_prod Int.natAbsHom x Finset.univ
  rw [habs]
  have hy : ∀ i, (x i).natAbs ≠ 0 := fun i => Int.natAbs_ne_zero.2 (hx i)
  have hd : ∀ i, p i ^ 2 ∣ (x i).natAbs := fun i => by
    have := Int.natAbs_dvd_natAbs.2 (hdvd i)
    simpa [Int.natAbs_pow] using this
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hy i))
    (radical_mul_primes_dvd_prod _ p hp hy hd)

end w_arith.FinitePolynomialEstimates
