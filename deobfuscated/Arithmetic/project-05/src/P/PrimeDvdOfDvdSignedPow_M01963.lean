module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace finite_search_condition_2

theorem prime_dvd_of_dvd_signed_pow {p A N : ℕ} (hp : p.Prime) {x : ℤ} (hx : x = (A : ℤ) ^ N ∨ x = -(A : ℤ) ^ N)
    (h : (p : ℤ) ∣ x) : p ∣ A := by
  have h' : (p : ℤ) ∣ ((A ^ N : ℕ) : ℤ) := by
    rcases hx with rfl | rfl
    · simpa using h
    · simpa using h
  exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')

end finite_search_condition_2

open finite_search_condition_2 in
theorem finite_search_condition_3 : finite_search_condition_2 := by
  intro N A B A' B' hcop
  set v : Fin 4 → ℤ := ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] with wed_100
  set g := Finset.univ.gcd v with hg
  have house_nonneg_1 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have habs : g.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpg => hp.one_lt.ne' ?_
    have h_loc_17156 : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpg
    have key : ∀ i, (p : ℤ) ∣ v i := fun i => h_loc_17156.trans (hdvd i)
    exact hcop p (prime_dvd_of_dvd_signed_pow hp (Or.inl rfl) (key 0)) (prime_dvd_of_dvd_signed_pow hp (Or.inl rfl) (key 1))
      (prime_dvd_of_dvd_signed_pow hp (Or.inr rfl) (key 2)) (prime_dvd_of_dvd_signed_pow hp (Or.inr rfl) (key 3))
  omega

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
