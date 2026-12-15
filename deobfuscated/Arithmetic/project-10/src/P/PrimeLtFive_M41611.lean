module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem prime_lt_five {p : ℕ} (hp : p.Prime) (h : p < 5) :
    p = 2 ∨ p = 3 := by
  interval_cases p <;> first | omega | norm_num at hp

private theorem prime_dvd_thirty_six_lt_five {p : ℕ} (hp : p.Prime) (h : p ∣ 36) : p < 5 := by
  rcases hp.dvd_mul.1 (show p ∣ 2 ^ 2 * 3 ^ 2 by norm_num [h]) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega

private theorem prime_power_dvd_scaled_invariant_cube {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) {p e : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hs : prime_power_residue p e A B ≠ 0) :
    p ^ e ∣ 36 * (weierstrass_invariant A B).natAbs ^ 3 := by
  have := Fact.mk hp
  have hD' : (weierstrass_invariant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have com_102 : p ^ modular_pair_count p A B ∣ (weierstrass_invariant A B).natAbs := pow_padicValNat_dvd
  have h_loc_18716 : p < 5 → p ^ 2 ∣ 36 := fun h5 => by
    rcases prime_lt_five hp h5 with rfl | rfl <;> norm_num
  unfold prime_power_residue at hs
  by_cases h1 : e = 1
  · subst h1
    have intermediate_field_valuation_condition_holds_3 : prime_pair_condition_2 p A B := by
      by_contra h
      simp [h] at hs
    rw [pow_one]
    rcases intermediate_field_valuation_condition_holds_3 with h5 | ⟨h2, -⟩
    · exact ((dvd_pow_self p two_ne_zero).trans (h_loc_18716 h5)).mul_right _
    · have h_loc_2611 : p ∣ (weierstrass_invariant A B).natAbs :=
        Int.ofNat_dvd_left.1 ((dvd_pow_self _ two_ne_zero).trans h2)
      exact (h_loc_2611.trans (dvd_pow_self _ three_ne_zero)).mul_left _
  · simp only [he, h1, ↓reduceIte] at hs
    have hc : weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition_2 p A B ∧ prime_pair_condition p A B ∧
        local_prime_bound_1 p A B + 2 = e := by
      by_contra h
      simp [h] at hs
    obtain ⟨-, intermediate_field_valuation_condition_holds_3, -, hk⟩ := hc
    have hle : e ≤ modular_pair_count p A B + 2 := by
      rw [← hk, local_prime_bound_1]
      omega
    rcases intermediate_field_valuation_condition_holds_3 with h5 | ⟨h2, -⟩
    · calc p ^ e ∣ p ^ (2 + modular_pair_count p A B) := pow_dvd_pow p (by omega)
        _ = p ^ 2 * p ^ modular_pair_count p A B := pow_add _ _ _
        _ ∣ 36 * (weierstrass_invariant A B).natAbs ^ 3 :=
          mul_dvd_mul (h_loc_18716 h5) (com_102.trans (dvd_pow_self _ three_ne_zero))
    · have h2' : 2 ≤ modular_pair_count p A B :=
        (padicValNat_dvd_iff_le hD').1 (Int.ofNat_dvd_left.1 (by exact_mod_cast h2))
      calc p ^ e ∣ p ^ (modular_pair_count p A B * 3) := pow_dvd_pow p (by omega)
        _ = (p ^ modular_pair_count p A B) ^ 3 := pow_mul _ _ _
        _ ∣ (weierstrass_invariant A B).natAbs ^ 3 := pow_dvd_pow_of_dvd com_102 3
        _ ∣ 36 * (weierstrass_invariant A B).natAbs ^ 3 := dvd_mul_left _ _

private theorem support_dvd_scaled_invariant_cube {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hs : integer_pair_expression n A B ≠ 0) : n ∣ 36 * (weierstrass_invariant A B).natAbs ^ 3 := by
  have hM : 36 * (weierstrass_invariant A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.2 hD))
  refine (Nat.factorization_prime_le_iff_dvd (by omega) hM).1 fun p hp => ?_
  by_cases he : n.factorization p = 0
  · rw [he]
    exact Nat.zero_le _
  · have hloc := Finsupp.prod_ne_zero_iff.1 hs p (Finsupp.mem_support_iff.2 he)
    exact (hp.pow_dvd_iff_le_factorization hM).1 (prime_power_dvd_scaled_invariant_cube hD hp he hloc)

private theorem prime_power_support_card_le_three (p K : ℕ) (A B : ℤ) :
    ∑ e ∈ Finset.range (K + 1), (if prime_power_residue p e A B ≠ 0 then 1 else 0) ≤ 3 := by
  calc _ ≤ ∑ e ∈ Finset.range (K + 1), ((if e = 0 then 1 else 0) + (if e = 1 then 1 else 0) +
        (if e = local_prime_bound_1 p A B + 2 then 1 else 0)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hs : prime_power_residue p e A B = 0
        · simp [hs]
        · have : e = 0 ∨ e = 1 ∨ e = local_prime_bound_1 p A B + 2 := by
            by_contra h
            simp only [not_or] at h
            exact hs (by simp [prime_power_residue, h.1, h.2.1, Ne.symm h.2.2])
          rcases this with rfl | rfl | rfl <;> simp [hs]
    _ ≤ 1 + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr <;> (rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)

private theorem integer_pair_support_card_bound {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0)
    (hfac : finite_prime_condition_8) (height_bound_prod : sum_divisors_eq_prod_prime_power_sums) :
    ((36 * (weierstrass_invariant A B).natAbs ^ 3).divisors.filter fun n => integer_pair_expression n A B ≠ 0).card ≤
      9 * 3 ^ (integer_pair_modulus A B).primeFactors.card := by
  set M := 36 * (weierstrass_invariant A B).natAbs ^ 3 with h_arg_5284
  have hD' : (weierstrass_invariant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD')
  set g : ℕ → ℕ → ℕ := fun p e => if prime_power_residue p e A B ≠ 0 then 1 else 0 with hg
  have hg0 : ∀ p, g p 0 = 1 := fun p => by simp [hg, prime_power_residue]
  have hcard : (M.divisors.filter fun n => integer_pair_expression n A B ≠ 0).card =
      ∑ n ∈ M.divisors, n.factorization.prod g := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hs
    · exact (Finset.prod_eq_one fun p hp => by simp [hg, Finsupp.prod_ne_zero_iff.1 hs p hp]).symm
    · obtain ⟨p, hp, hp0⟩ :
          ∃ p ∈ n.factorization.support, prime_power_residue p (n.factorization p) A B = 0 := by
        by_contra h
        push Not at h
        exact hs (Finsupp.prod_ne_zero_iff.2 h)
      exact (Finset.prod_eq_zero hp (by simp [hg, hp0])).symm
  have hsub : M.primeFactors ⊆ insert 2 (insert 3 (integer_pair_modulus A B).primeFactors) := by
    intro p h_loc_18412
    obtain ⟨hp, hpdvd, -⟩ := Nat.mem_primeFactors.1 h_loc_18412
    by_cases h5 : p < 5
    · rcases prime_lt_five hp h5 with rfl | rfl <;> simp
    · have h_loc_2611 : p ∣ (weierstrass_invariant A B).natAbs := by
        rcases hp.dvd_mul.1 hpdvd with h_loc_21707 | ten_101
        · exact absurd (prime_dvd_thirty_six_lt_five hp h_loc_21707) h5
        · exact hp.dvd_of_dvd_pow ten_101
      have h_loc_3113 : (integer_pair_modulus A B).factorization p = local_prime_count p A B :=
        ((hfac A B hD).2 p hp).2.2.1
      have hpos : local_prime_count p A B ≠ 0 := by
        simp only [local_prime_count, h5, Int.ofNat_dvd_left.2 h_loc_2611, ↓reduceIte]
        split_ifs <;> norm_num
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, h_loc_3113]
      exact hpos
  calc (M.divisors.filter fun n => integer_pair_expression n A B ≠ 0).card
      = ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e := by
        rw [hcard, height_bound_prod ℕ g hg0 M hM]
    _ ≤ 3 ^ M.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ fun p _ => prime_power_support_card_le_three p _ A B
    _ ≤ 3 ^ (2 + (integer_pair_modulus A B).primeFactors.card) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine (Finset.card_le_card hsub).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le 3 (integer_pair_modulus A B).primeFactors
        omega
    _ = 9 * 3 ^ (integer_pair_modulus A B).primeFactors.card := by
        rw [pow_add]
        norm_num

theorem prime_support_estimate : prime_factor_hypothesis := fun hfac height_bound_prod _ _ hD =>
  ⟨fun _ hn hs => support_dvd_scaled_invariant_cube hD hn hs, integer_pair_support_card_bound hD hfac height_bound_prod⟩

end Corollaries_1.ConductorCount_1
