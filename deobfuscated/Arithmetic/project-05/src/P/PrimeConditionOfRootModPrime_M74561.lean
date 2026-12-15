module
public import P.SieveCountBound_M28414

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace prime_polynomial_condition_5

theorem polynomial_complexity_one (f : ℤ[X]) : polynomial_complexity f 1 = 1 := by
  simp [polynomial_complexity]

theorem polynomial_complexity_le (f : ℤ[X]) (n : ℕ) : polynomial_complexity f n ≤ n := by
  unfold polynomial_complexity
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem polynomial_complexity_prod_prime_powers (hM : root_count_multiplicative) (f : ℤ[X]) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    polynomial_complexity f (∏ p ∈ S, p ^ k) = ∏ p ∈ S, polynomial_complexity f (p ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polynomial_complexity_one]
  | insert a S ha ih =>
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ k) (∏ p ∈ S, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow k k ?_
      exact (Nat.coprime_primes hpa (hS' p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hM f _ _ hcop, ih hS']

end prime_polynomial_condition_5

open prime_polynomial_condition_5 in
theorem prime_condition_of_root_mod_prime (hM : root_count_multiplicative) (hB : polynomial_factor_mod_prime) (hP : root_count_mod_prime_le_nat_degree)
    (hL : polynomial_root_mod_prime) : prime_polynomial_condition_5 := by
  classical
  intro f k hsep exists_weighted_homogeneous_monic_relation hk
  obtain ⟨u, w, D, hD, h_loc_9115⟩ := hB f hsep
  have hf : f ≠ 0 := by
    rintro rfl
    simp at exists_weighted_homogeneous_monic_relation
  set E : ℤ := D * f.leadingCoeff with h_arg_13479
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_arg_7160
  refine ⟨∏ p ∈ P, p ^ k, fun d hd => ?_⟩
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdk : d ^ k = ∏ p ∈ d.primeFactors, p ^ k := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
  have hloc : ∀ p ∈ d.primeFactors,
      polynomial_complexity f (p ^ k) ≤ (if p ∈ P then p ^ k else 1) * f.natDegree := by
    intro p hp
    have hpp := hprime p hp
    split_ifs with h_loc_19534
    · exact (polynomial_complexity_le f _).trans (Nat.le_mul_of_pos_right _ exists_weighted_homogeneous_monic_relation)
    · have h_loc_10796 : ¬ (p : ℤ) ∣ E := by
        intro h
        exact h_loc_19534 (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hE⟩)
      have h_le_3980 : ¬ (p : ℤ) ∣ D := fun h => h_loc_10796 (h.mul_right _)
      have hnl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => h_loc_10796 (h.mul_left _)
      rw [one_mul]
      exact (hL f u w D h_loc_9115 p hpp h_le_3980 k hk).trans (hP f p hpp hnl)
  have hsub : (d.primeFactors.filter (· ∈ P)) ⊆ P := fun _ hx => (Finset.mem_filter.mp hx).2
  have hC : ∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k ≤ ∏ p ∈ P, p ^ k := by
    refine Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k
  calc polynomial_complexity f (d ^ k) = ∏ p ∈ d.primeFactors, polynomial_complexity f (p ^ k) := by
        rw [hdk, polynomial_complexity_prod_prime_powers hM f k _ hprime]
    _ ≤ ∏ p ∈ d.primeFactors, (if p ∈ P then p ^ k else 1) * f.natDegree :=
        Finset.prod_le_prod hloc
    _ = (∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k) * f.natDegree ^ d.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ (∏ p ∈ P, p ^ k) * f.natDegree ^ d.primeFactors.card := Nat.mul_le_mul_right _ hC

end w_arith.FinitePolynomialEstimates
