module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 Real

private theorem integer_pair_modulus_pos (A B : ℤ) : 0 < integer_pair_modulus A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

theorem finite_prime_real_estimate : prime_sum_condition := by
  intro h_loc_10644 h_loc_5205 f n X Y hX hY A B htail
  obtain ⟨d, A', B', hd, -, -, -, -, h_mem_1673, -, hcard⟩ := h_loc_10644 f X Y hX hY A B htail
  set N := integer_pair_modulus A' B'
  have hN := integer_pair_modulus_pos A' B'
  have h_loc_7353 : ((d * N : ℕ) : ℝ) ≤ X :=
    calc ((d * N : ℕ) : ℝ) = d * N := by push_cast; rfl
    _ ≤ d ^ 12 * N := by
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hd) (by norm_num)
    _ ≤ X := h_mem_1673
  have htwo : (2 : ℝ) ^ (d * N).primeFactors.card ≤ two_parameter_polynomial_degree_bound n * X ^ (1 / ((n : ℝ) + 1)) :=
    (h_loc_5205 n (d * N) (Nat.one_le_iff_ne_zero.2 (by positivity))).trans
      (by gcongr)
  calc (3 : ℝ) ^ (integer_pair_modulus A B).primeFactors.card
      ≤ 3 ^ (d * N).primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ ((2 : ℝ) ^ (d * N).primeFactors.card) ^ 2 := by
      rw [← pow_mul, pow_mul']
      gcongr
      norm_num
    _ ≤ (two_parameter_polynomial_degree_bound n * X ^ (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
    _ = (two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [mul_pow, ← rpow_mul_natCast (by linarith)]
      congr 2
      push_cast
      ring

end Corollaries_1.ConductorCount_1
