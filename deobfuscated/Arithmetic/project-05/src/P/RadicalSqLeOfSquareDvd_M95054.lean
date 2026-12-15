module
public import P.CombinatorialBound_M18343

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem radical_sq_le_of_square_dvd {K m : ℕ} (hm : 0 < m)
    (h : ∀ p, p.Prime → K ≤ p → p ∣ m → p ^ 2 ∣ m) : naturalRadical_1 m ^ 2 ≤ finite_family_size_bound_3 K m * m := by
  classical
  have hdvd : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have projection_intertwines_matrix := Nat.dvd_of_mem_primeFactors hp
    split_ifs with hK
    · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hm.ne' projection_intertwines_matrix).ne'
    · exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hm.ne').1 (h p hpp (not_lt.1 hK) projection_intertwines_matrix))
  have hsplit : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) =
      finite_family_size_bound_3 K m * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), finite_family_size_bound_3]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).2
    · exact Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.1 hp).2
  have h_loc_1568 : naturalRadical_1 m ^ 2 = finite_family_size_bound_3 K m ^ 2 * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [naturalRadical_1, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), mul_pow, finite_family_size_bound_3,
      Finset.prod_pow]
  calc naturalRadical_1 m ^ 2 = finite_family_size_bound_3 K m * ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) := by
        rw [h_loc_1568, hsplit]; ring
    _ ≤ finite_family_size_bound_3 K m * m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hdvd)

end Corollaries_1
