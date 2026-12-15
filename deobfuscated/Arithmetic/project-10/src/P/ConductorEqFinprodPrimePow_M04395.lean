module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem conductor_eq_finprod_prime_pow (A B : ℤ) :
    conductor_1 (curve_of_invariants A B) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ local_discriminant_exponent p A B :=
  finprod_congr fun p ↦ by simp [local_discriminant_exponent, p.2]

private theorem prime_eq_two_or_three_or_ge_five {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem weierstrass_conductor_formula_1 : local_conductor_condition := by
  intro h_loc_3113 A B h_loc_10644 hD
  have h_loc_19329 : ∀ p : ℕ, p.Prime → 5 ≤ p → local_discriminant_exponent p A B = local_prime_count p A B :=
    fun p hp h5 ↦ h_loc_3113 p hp h5 A B (h_loc_10644 p hp) hD
  have hD' : (weierstrass_invariant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  set T : Finset ℕ := {p ∈ (weierstrass_invariant A B).natAbs.primeFactors | 5 ≤ p} with hT
  have hprime : ∀ p ∈ insert 2 (insert 3 T), p.Prime := by
    simp only [Finset.mem_insert, hT, Finset.mem_filter, Nat.mem_primeFactors]
    rintro p (rfl | rfl | ⟨⟨hp, -⟩, -⟩)
    exacts [Nat.prime_two, Nat.prime_three, hp]
  have hsupp :
      Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ local_discriminant_exponent p A B) ⊆
      ((insert 2 (insert 3 T)).subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_insert, hT, Finset.mem_filter,
      Nat.mem_primeFactors]
    rcases prime_eq_two_or_three_or_ge_five p.2 with h | h | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨⟨p.2, ?_, hD'⟩, h5⟩)
    by_contra hdvd
    refine hp ?_
    dsimp only
    simp [h_loc_19329 p p.2 h5, local_prime_count, show ¬ (p : ℕ) < 5 by omega, Int.natCast_dvd, hdvd]
  have h_loc_20011 : (2 : ℕ) ∉ insert 3 T := by simp [hT]
  have h_le_3293 : (3 : ℕ) ∉ T := by simp [hT]
  rw [conductor_eq_finprod_prime_pow]
  change ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ local_discriminant_exponent p A B = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ local_discriminant_exponent n A B),
    Finset.filter_true_of_mem hprime,
    Finset.prod_insert h_loc_20011, Finset.prod_insert h_le_3293, integer_pair_bound_1, integer_pair_modulus,
    ← hT, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [hT, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp, hdvd, -⟩, h5⟩ := hp
  split_ifs with hA <;>
    simp [h_loc_19329 p hp h5, local_prime_count, show ¬ p < 5 by omega, Int.natCast_dvd, hdvd, hA]

end Corollaries_1.ConductorCount_1
