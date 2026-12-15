module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exists_prime_power_of_dvd_ite (x : ℤ) (p : ℕ) :
    ∃ k : ℕ, (if (p : ℤ) ∣ x then p ^ 2 else p) = p ^ k := by
  split_ifs
  · exact ⟨2, rfl⟩
  · exact ⟨1, (pow_one p).symm⟩

theorem prime_measure_continuity : differentiability_condition_12 := by
  intro h_arg_5855 h_loc_9444 h_loc_7730 W M f a _ hE hf
  obtain ⟨-, harnack_imaginary_part, hrec⟩ := hE
  have h_le_3927 : a 1 ≠ 0 := by rw [harnack_imaginary_part]; exact one_ne_zero
  unfold weierstrass_conductor_1 integer_pair_size
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨k, hk⟩ := exists_prime_power_of_dvd_ite W.c₄ p
    obtain ⟨l, hl⟩ := exists_prime_power_of_dvd_ite W.c₄ q
    simp only [Function.onFun]
    rw [hk, hl, ← Nat.coprime_iff_isRelPrime]
    exact Nat.coprime_pow_primes k l (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hpq
  · intro p hp
    obtain ⟨hpp, h_loc_1467, -⟩ := Nat.mem_primeFactors.1 hp
    have hdvd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 h_loc_1467
    have exists_square_parameter_configuration : ∀ n, a (p * n) = frobenius_trace W p * a n := by
      intro n
      simp [hrec p n hpp, frobenius_trace_1, hdvd]
    have trace_bound_of_entry_bounds := (h_arg_5855 W p hpp).2 hdvd
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at trace_bound_of_entry_bounds
      have h0 : frobenius_trace W p = 0 := (pow_eq_zero_iff two_ne_zero).1 trace_bound_of_entry_bounds
      exact h_loc_7730 M p f a hpp hf h_le_3927 fun n => by rw [exists_square_parameter_configuration, h0, zero_mul]
    · exact h_loc_9444 M p f a (frobenius_trace W p) hpp hf h_le_3927 exists_square_parameter_configuration

end Corollaries_1
