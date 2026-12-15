module
public import P.ConstantPowerFreeCount_M96904

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates

namespace constant_power_free_count

open Polynomial ArithmeticFunction

open scoped Classical in
theorem power_free_count_constant (c : ℤ) (k X : ℕ) : polynomial_solution_count (C c) k X = if prime_power_condition_2 k c then X else 0 := by
  unfold polynomial_solution_count
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem polynomial_complexity_constant (c : ℤ) (n : ℕ) : polynomial_complexity (C c) n = if (n : ℤ) ∣ c then n else 0 := by
  unfold polynomial_complexity
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem moebius_weight_constant (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (moebius d : ℝ) * polynomial_complexity (C c) (d ^ k) / (d : ℝ) ^ k =
      if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0 := by
  rw [polynomial_complexity_constant]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  by_cases height_ratio_le : ((d : ℕ) : ℤ) ^ k ∣ c
  · have hle : d ≤ c.natAbs := by
      have h1 : d ^ k ∣ c.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr height_ratio_le
        simpa [Int.natAbs_pow] using this
      exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1)
    have hmem : d ∈ Finset.Icc 1 c.natAbs := Finset.mem_Icc.mpr ⟨hd, hle⟩
    have hcast : (((d ^ k : ℕ) : ℤ)) ∣ c := by exact_mod_cast height_ratio_le
    simp only [hcast, hmem, height_ratio_le, and_self, ↓reduceIte]
    push_cast
    field_simp
  · simp [height_ratio_le]

open scoped Classical in
theorem integer_polynomial_weight_constant (hM : moebius_power_divisor_sieve_identity) (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    integer_polynomial_weight (C c) k = if prime_power_condition_2 k c then 1 else 0 := by
  classical
  unfold integer_polynomial_weight
  simp_rw [moebius_weight_constant c hc k hk]
  rw [tsum_eq_sum (s := Finset.Icc 1 c.natAbs) (fun d hd => by simp [hd])]
  have key := hM k c c.natAbs hk hc le_rfl
  rw [Finset.sum_filter] at key
  have hsum : ∑ d ∈ Finset.Icc 1 c.natAbs,
      (if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0) =
      ((∑ d ∈ Finset.Icc 1 c.natAbs, if ((d : ℕ) : ℤ) ^ k ∣ c then moebius d else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [hd, true_and]
  rw [hsum, key]
  split_ifs <;> simp

end constant_power_free_count

open Polynomial constant_power_free_count in
theorem constant_power_free_count_of_prime_reduction (hM : moebius_power_divisor_sieve_identity) : constant_power_free_count := by
  intro f hsep exists_weighted_homogeneous_monic_relation k hk X
  have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero exists_weighted_homogeneous_monic_relation
  set c := f.coeff 0
  have hc : c ≠ 0 := by
    intro h0
    rw [hf, h0, map_zero, Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  rw [hf, power_free_count_constant, integer_polynomial_weight_constant hM c hc k (by omega)]
  split_ifs <;> simp

end w_arith.FinitePolynomialEstimates
