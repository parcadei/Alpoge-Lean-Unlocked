module
public import P.FiniteEvaluationCondition_M00949
public import P.PrimeConditionOfRootModPrime_M74561

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

namespace roots_mod_pow_bound

theorem prod_prime_factor_pows_le (n k : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ k ≤ n ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)) k

end roots_mod_pow_bound

open prime_polynomial_condition_5 roots_mod_pow_bound in
theorem roots_mod_pow_bound_of_bezout (hM : root_count_multiplicative) (hB : exists_bounded_bezout_identity) (hP : root_count_mod_prime_le_nat_degree)
    (hL : polynomial_root_mod_prime) : roots_mod_pow_bound := by
  classical
  intro f H k hsep exists_weighted_homogeneous_monic_relation hH hk d hd
  obtain ⟨u, w, D, hD, h_le_3096, h_loc_9115⟩ := hB f hsep exists_weighted_homogeneous_monic_relation H hH
  have hf : f ≠ 0 := by
    rintro rfl
    simp at exists_weighted_homogeneous_monic_relation
  set E : ℤ := D * f.leadingCoeff with h_arg_13479
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_arg_7160
  have h_le_4664 : E.natAbs ≤ integer_polynomial_height_1 f.natDegree H * H := by
    have h1 : (D.natAbs : ℤ) ≤ integer_polynomial_height_1 f.natDegree H := by rwa [Int.natCast_natAbs]
    have h2 : (f.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [Int.natCast_natAbs]
      exact hH _
    rw [h_arg_13479, Int.natAbs_mul]
    exact Nat.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hle_118 : ∏ p ∈ P, p ^ k ≤ polynomial_height_complexity_bound f.natDegree H k :=
    (prod_prime_factor_pows_le _ k (Int.natAbs_ne_zero.mpr hE)).trans (Nat.pow_le_pow_left h_le_4664 k)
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
    _ ≤ polynomial_height_complexity_bound f.natDegree H k * f.natDegree ^ d.primeFactors.card :=
        Nat.mul_le_mul_right _ (hC.trans hle_118)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
