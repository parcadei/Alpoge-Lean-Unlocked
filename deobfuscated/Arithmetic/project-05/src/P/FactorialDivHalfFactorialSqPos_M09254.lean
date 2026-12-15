module
public import P.CountMulPrimePartDvdFactorial_M76914
public import P.FactorialDivHalfFactorialSqLe_M37650
public import P.FactorialMulPowLeCountBound_M54406
public import P.CountNePerfectPower_M33644
public import P.EventuallyPowDominatesSqrtFactor_M98910

@[expose] public section

namespace Corollaries_1

private theorem factorial_div_half_factorial_sq_pos (k : ℕ) :
    0 < Nat.factorial k / Nat.factorial (k / 2) ^ 2 := by
  refine Nat.div_pos ?_ (by positivity)
  have h1 : Nat.factorial (k / 2) ≤ Nat.factorial (k - k / 2) := Nat.factorial_le (by omega)
  have h2 : Nat.factorial (k / 2) * Nat.factorial (k - k / 2) ≤ Nat.factorial k := by
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (k / 2) (k - k / 2)
    rw [show k / 2 + (k - k / 2) = k by omega] at h
    exact Nat.le_of_dvd (Nat.factorial_pos k) h
  calc Nat.factorial (k / 2) ^ 2 = Nat.factorial (k / 2) * Nat.factorial (k / 2) := sq _
    _ ≤ Nat.factorial (k / 2) * Nat.factorial (k - k / 2) := Nat.mul_le_mul_left _ h1
    _ ≤ Nat.factorial k := h2

private theorem square_count_mul_prime_part_le {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : combinatorial_count_bound n d k = y ^ 2) (hH : combinatorial_bound n d k * combinatorial_bound n d k < k ^ 3) :
    combinatorial_count_bound n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≤
      Nat.factorial k * ((k + 1) * 2 ^ k) * combinatorial_bound n d k ^ Nat.sqrt (combinatorial_bound n d k) := by
  have hS : 0 < prime_search_bound (combinatorial_bound n d k) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have hU : 0 < Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) *
      prime_search_bound (combinatorial_bound n d k) :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (factorial_div_half_factorial_sq_pos k)) hS
  calc _ ≤ Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) *
        prime_search_bound (combinatorial_bound n d k) :=
        Nat.le_of_dvd hU (count_mul_prime_part_dvd_factorial hn hd hnd hy hH)
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (factorial_div_half_factorial_sq_le k))
        (prime_product_le_pow_sqrt _)

theorem exists_length_bound_of_square_product : ∃ K : ℕ, ∀ n d k y : ℕ, 0 < n → 0 < d → n.Coprime d → combinatorial_count_bound n d k = y ^ 2 →
    combinatorial_bound n d k * combinatorial_bound n d k < k ^ 3 → k < K := by
  obtain ⟨K₁, hK₁⟩ := eventually_pow_dominates_sqrt_factor (show 2 < 3 by norm_num)
  obtain ⟨K₂, hK₂⟩ := eventually_pow_dominates_sqrt_factor (show 1 < 2 by norm_num)
  obtain ⟨K₃, hK₃⟩ := eventually_pow_dominates_sqrt_factor (show 2 < 4 by norm_num)
  refine ⟨max (max K₁ K₂) (max K₃ 3), fun n d k y hn hd hnd hy hH => ?_⟩
  by_contra hk
  simp only [not_lt, max_le_iff] at hk
  obtain ⟨⟨hk₁, hk₂⟩, hk₃, hk⟩ := hk
  have hU := square_count_mul_prime_part_le hn hd hnd hy hH
  have hD : 0 < ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  generalize combinatorial_bound n d k = H at hU hH
  have l₁ := hK₁ k hk₁ H hH
  have l₂ := hK₂ k hk₂ H hH
  have l₃ := hK₃ k hk₃ H hH
  generalize H ^ Nat.sqrt H = T at hU l₁ l₂ l₃
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hfac : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
  have hm : 0 < Nat.factorial m := Nat.factorial_pos m
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hd₃
  · by_cases hnk : m + 1 < n
    · have hP : combinatorial_count_bound n 1 (m + 1) ≤ Nat.factorial (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T :=
        le_trans (Nat.le_mul_of_pos_right _ hD) hU
      have hc : Nat.centralBinom (m + 1) ≤ (m + 1 + 1) * 2 ^ (m + 1) * T := by
        have h := le_trans (factorial_mul_central_binom_le_count hnk) hP
        rw [mul_assoc (Nat.factorial _)] at h
        exact le_of_mul_le_mul_left h (Nat.factorial_pos _)
      have h4 : 4 ^ (m + 1) ≤ 64 * (m + 1 + 1) ^ 4 * 2 ^ (m + 1) * T := by
        calc 4 ^ (m + 1) ≤ (2 * (m + 1) + 1) * Nat.centralBinom (m + 1) :=
              Nat.four_pow_le_two_mul_add_one_mul_centralBinom (m + 1)
          _ ≤ (2 * (m + 1) + 1) * ((m + 1 + 1) * 2 ^ (m + 1) * T) := Nat.mul_le_mul_left _ hc
          _ = ((2 * (m + 1) + 1) * (m + 1 + 1)) * (2 ^ (m + 1) * T) := by ring
          _ ≤ 64 * (m + 1 + 1) ^ 4 * (2 ^ (m + 1) * T) := Nat.mul_le_mul_right _ (by nlinarith)
          _ = _ := by ring
      exact absurd (lt_of_le_of_lt h4 l₃) (lt_irrefl _)
    · exact count_ne_perfect_power hn (not_lt.1 hnk) (by omega) le_rfl hy
  · have h2 : ∏ p ∈ (2 : ℕ).primeFactors, p ^ (Nat.factorial (m + 1)).factorization p =
        2 ^ (Nat.factorial (m + 1)).factorization 2 := by
      rw [Nat.prime_two.primeFactors, Finset.prod_singleton]
    rw [h2] at hU
    have hei_109 := factorial_mul_pow_le_count_bound 2 (m + 1) hn
    rw [Nat.add_sub_cancel] at hei_109
    have htwo := two_pow_le_factorial_part_mul (m + 1)
    generalize (Nat.factorial (m + 1)).factorization 2 = f at hU htwo
    have h5 : 2 ^ m * Nat.factorial m * 2 ^ f ≤
        (m + 1) * Nat.factorial m * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      rw [← hfac]; exact le_trans (Nat.mul_le_mul_right _ hei_109) hU
    have abv_100 : 2 ^ m * 2 ^ f ≤ (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      refine le_of_mul_le_mul_left ?_ hm
      calc Nat.factorial m * (2 ^ m * 2 ^ f) = 2 ^ m * Nat.factorial m * 2 ^ f := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h7 : 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (64 * (m + 1 + 1) ^ 4 * 1 ^ (m + 1) * T) := by
      calc 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (2 * (m + 1 + 1) * 2 ^ f) :=
            Nat.mul_le_mul_left _ htwo
        _ = 4 * (m + 1 + 1) * (2 ^ m * 2 ^ f) := by ring
        _ ≤ 4 * (m + 1 + 1) * ((m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T) := Nat.mul_le_mul_left _ abv_100
        _ = 2 ^ (m + 1) * ((4 * (m + 1) * (m + 1 + 1) ^ 2) * T) := by ring
        _ ≤ 2 ^ (m + 1) * (64 * (m + 1 + 1) ^ 4 * 1 ^ (m + 1) * T) := by
          rw [one_pow, mul_one]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
    have h_loc_9582 := le_of_mul_le_mul_left h7 (by positivity)
    exact absurd (lt_of_le_of_lt h_loc_9582 l₂) (lt_irrefl _)
  · have hei_109 := factorial_mul_pow_le_count_bound d (m + 1) hn
    rw [Nat.add_sub_cancel] at hei_109
    have h3 : 3 ^ m * Nat.factorial m ≤ (m + 1) * Nat.factorial m * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      rw [← hfac]
      calc 3 ^ m * Nat.factorial m ≤ d ^ m * Nat.factorial m :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd₃ m)
        _ ≤ combinatorial_count_bound n d (m + 1) := hei_109
        _ ≤ _ := le_trans (Nat.le_mul_of_pos_right _ hD) hU
    have h4 : 3 ^ m ≤ (m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T := by
      refine le_of_mul_le_mul_left ?_ hm
      calc Nat.factorial m * 3 ^ m = 3 ^ m * Nat.factorial m := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h5 : 3 ^ (m + 1) ≤ 64 * (m + 1 + 1) ^ 4 * 2 ^ (m + 1) * T := by
      calc 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        _ ≤ 3 * ((m + 1) * ((m + 1 + 1) * 2 ^ (m + 1)) * T) := Nat.mul_le_mul_left _ h4
        _ = (3 * (m + 1) * (m + 1 + 1)) * (2 ^ (m + 1) * T) := by ring
        _ ≤ 64 * (m + 1 + 1) ^ 4 * (2 ^ (m + 1) * T) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    exact absurd (lt_of_le_of_lt h5 l₁) (lt_irrefl _)

end Corollaries_1
