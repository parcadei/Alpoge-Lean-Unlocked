module

public import P.PrimeFactorCondition_M77324

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

private lemma linear_factor_le_sieve_bound (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ polynomial_size_bound_7 d H b :=
  Nat.le_add_left _ _

private lemma resultant_bound_add_degree_le (d H b : ℕ) :
    coefficient_height_power_bound d H + d ≤ polynomial_size_bound_7 d H b := by
  unfold polynomial_size_bound_7
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma sieve_factor_le_of_pow_bound (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : polynomial_count_bound K d H k a b ≤ N) (h_loc_4797 : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * polynomial_size_bound_7 d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * polynomial_size_bound_7 d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) h_loc_4797
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem polynomial_sieve_estimate_1 : prime_polynomial_hypothesis := by
  intro h_loc_6431 h_arg_11120 h_loc_16225 K hK f hf H hH k hk a b N L hN h_loc_4797 h_loc_21568
  have h_loc_20426 := resultant_bound_add_degree_le f.natDegree H b
  have h_loc_23675 := linear_factor_le_sieve_bound f.natDegree H b
  have hper := sieve_factor_le_of_pow_bound K hN h_loc_4797
  obtain ⟨h_arg_518, h_arg_8317⟩ := h_loc_6431 f hf H hH k hk (polynomial_size_bound_7 f.natDegree H b) h_loc_20426
  have h_mem_1944 := h_loc_16225 K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) h_loc_4797 h_loc_21568
  have hE := abs_le.1 (h_arg_11120 f k (polynomial_size_bound_7 f.natDegree H b) N L)
  set z := polynomial_size_bound_7 f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := polynomial_density f k with hc
  have h_subset_71 : (count_interval_polynomial_values f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold count_interval_polynomial_values
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have h_mem_251 : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (count_interval_polynomial_values f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | integer_degree_condition_1 k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold count_interval_polynomial_values
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨h_ne_zero_553, h_le_6811⟩ := hm
    by_cases hpf : integer_degree_condition_1 k (f.eval m)
    · exact Or.inl ⟨h_ne_zero_553, hpf⟩
    · refine Or.inr ⟨h_ne_zero_553, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra eva_108
          push Not at eva_108
          exact hpf ⟨h0, eva_108⟩
        obtain ⟨p, hp, h_loc_17015⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) h_loc_17015⟩
        by_contra hpz
        push Not at hpz
        exact h_le_6811 p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ h_loc_17015
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h_lt_325 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h_loc_6089 : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h_loc_7510 : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast h_loc_23675
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) h_loc_7510
  have h_lt_573 : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have h_le_6762 : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right h_arg_8317 h_lt_325
  have h_le_3946 : 0 ≤ (P - c) * L := mul_nonneg h_arg_518 h_lt_325
  have spe_100 : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have h_loc_10927 : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [spe_100] at h4 h_mem_1944
  rw [h_loc_10927] at h_lt_573
  rw [abs_le]
  constructor <;> linarith

end Corollaries_1.power_nonresonance
