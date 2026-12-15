module
public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private lemma exists_szpiro_pair_scaling_1 (n : ℕ) :
    ∀ A B : ℤ, A.natAbs + B.natAbs = n → (A ≠ 0 ∨ B ≠ 0) → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧
      A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧ szpiro_pair_condition A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hAB
  by_cases h_loc_10644 : szpiro_pair_condition A B
  · exact ⟨1, A, B, le_rfl, by simp, by simp, h_loc_10644⟩
  simp only [szpiro_pair_condition, not_forall, not_not] at h_loc_10644
  obtain ⟨p, hp, ⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩ := h_loc_10644
  have eva_108 : A₁ ≠ 0 ∨ B₁ ≠ 0 := hAB.imp right_ne_zero_of_mul right_ne_zero_of_mul
  have h4 : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have abv_100 : 1 < p ^ 6 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have hlt : A₁.natAbs + B₁.natAbs < n := by
    subst hn
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rcases eva_108 with hA | hB
    · have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hA) h4
      have := Nat.le_mul_of_pos_left B₁.natAbs (by omega : 0 < p ^ 6)
      omega
    · have := Nat.le_mul_of_pos_left A₁.natAbs (by omega : 0 < p ^ 4)
      have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hB) abv_100
      omega
  obtain ⟨d, A', B', hd, rfl, rfl, hr⟩ := ih _ hlt A₁ B₁ rfl eva_108
  exact ⟨p * d, A', B', Nat.mul_pos hp.pos hd, by push_cast; ring, by push_cast; ring, hr⟩

theorem integer_pair_prime_bound : local_count_condition := by
  intro A B hD
  refine exists_szpiro_pair_scaling_1 _ A B rfl ?_
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [weierstrass_invariant] at hD

end Corollaries_1.ConductorCount_1
