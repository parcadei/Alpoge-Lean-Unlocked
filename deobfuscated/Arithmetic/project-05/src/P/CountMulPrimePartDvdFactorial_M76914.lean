module
public import P.PrimeSqDvdProgressionTerm_M70379
public import P.FactorizationEqProgressionCount_M49491
public import P.PrimeProductLePowSqrt_M95508

@[expose] public section

namespace Corollaries_1

private lemma factorization_factorial_of_lt_prime_sq {p m : ℕ} (hp : p.Prime) (hm : m < p ^ 2) :
    (Nat.factorial m).factorization p = m / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rw [Nat.factorization_factorial hp (b := 2) (Nat.log_lt_of_lt_pow hm0.ne' hm)]
  simp

private lemma factorization_prod_prime_pow {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (hs q hq).ne_zero, Finset.sum_apply']
  split_ifs with hps
  · rw [Finset.sum_eq_single p (fun q hq hqp => by
        simp [Nat.factorization_pow, (hs q hq).factorization, hqp]) (by simp [hps])]
    simp [Nat.factorization_pow, (hs p hps).factorization]
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun h => hps (h ▸ hq)
    simp [Nat.factorization_pow, (hs q hq).factorization, hqp]
private lemma factorization_count_le_factorial_bound {n d k y p : ℕ} (hn : 0 < n) (hp : p.Prime) (hcop : p.Coprime d)
    (hy : combinatorial_count_bound n d k = y ^ 2) (h_loc_3057 : k ≤ combinatorial_bound n d k) (hsq : combinatorial_bound n d k < p ^ 2) :
    (combinatorial_count_bound n d k).factorization p ≤ (Nat.factorial k).factorization p +
      ((Nat.factorial k).factorization p - 2 * (Nat.factorial (k / 2)).factorization p) := by
  have h_lt_826 : k < p ^ 2 := lt_of_le_of_lt h_loc_3057 hsq
  have height_ratio_le : k / 2 / p = k / p / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [factorization_factorial_of_lt_prime_sq hp h_lt_826,
    factorization_factorial_of_lt_prime_sq hp (lt_of_le_of_lt (Nat.div_le_self _ _) h_lt_826), height_ratio_le]
  have hlo := div_le_card_progression n k hp.pos hcop
  have hhi := card_dvd_progression_le n k hp.pos hcop
  have hcard := factorization_eq_progression_count k hn hp hsq
  have heven : (combinatorial_count_bound n d k).factorization p = 2 * y.factorization p := by
    rw [hy, Nat.factorization_pow]
    simp
  omega

private lemma factorization_count_le_add_prime_product {n d k p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (h_loc_12330 : p ≤ Nat.sqrt (combinatorial_bound n d k)) :
    (combinatorial_count_bound n d k).factorization p ≤
      (Nat.factorial k).factorization p + (prime_search_bound (combinatorial_bound n d k)).factorization p := by
  have hmem : p ∈ (Finset.range (Nat.sqrt (combinatorial_bound n d k) + 1)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h_loc_12330), hp⟩
  have hS : (prime_search_bound (combinatorial_bound n d k)).factorization p = Nat.log p (combinatorial_bound n d k) := by
    unfold prime_search_bound
    rw [factorization_prod_prime_pow (fun q hq => (Finset.mem_filter.1 hq).2)]
    simp [hmem]
  rw [hS]
  exact progression_factorization_le k hn hp hpd
theorem count_mul_prime_part_dvd_factorial {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : combinatorial_count_bound n d k = y ^ 2) (hH : combinatorial_bound n d k * combinatorial_bound n d k < k ^ 3) :
    combinatorial_count_bound n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ∣
      Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) * prime_search_bound (combinatorial_bound n d k) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hH
    · exact hk
  have h_loc_3057 : k ≤ combinatorial_bound n d k := by
    have := Nat.le_mul_of_pos_right (k - 1) hd
    unfold combinatorial_bound
    omega
  have h_loc_12637 : admissible_counting_parameters n d k y 2 := ⟨hn, hd, hnd, le_rfl, hy⟩
  have h_ne_zero_861 : combinatorial_count_bound n d k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le hn (Nat.le_add_right _ _))
  have hD0 : ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h_loc_19878 : Nat.factorial (k / 2) ^ 2 ∣ Nat.factorial k := by
    rw [sq]
    exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
  have analytic_geometry : Nat.factorial k / Nat.factorial (k / 2) ^ 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) h_loc_19878) (by positivity)).ne'
  have hS0 : prime_search_bound (combinatorial_bound n d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero h_ne_zero_861 hD0)
    (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) analytic_geometry) hS0)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul h_ne_zero_861 hD0, Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) analytic_geometry) hS0,
    Nat.factorization_mul (Nat.factorial_ne_zero _) analytic_geometry, Nat.factorization_div h_loc_19878, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [factorization_prod_prime_pow (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  have h_le_3096 : (if p ∈ d.primeFactors then (Nat.factorial k).factorization p else 0) ≤
      (Nat.factorial k).factorization p := by
    split_ifs <;> omega
  by_cases hA : (combinatorial_count_bound n d k).factorization p = 0
  · rw [hA]
    omega
  have hpd : ¬ p ∣ d := by
    intro hpd
    refine hA (Nat.factorization_eq_zero_of_not_dvd fun h_mem_2162 => ?_)
    rw [combinatorial_count_bound, (Nat.Prime.prime hp).dvd_finsetProd_iff] at h_mem_2162
    obtain ⟨i, -, hi⟩ := h_mem_2162
    have hpn : p ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).1 hi
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hnd hpn hpd)
  have hpk : p < k := lt_of_not_ge fun hkp =>
    hA (Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_finite_count h_loc_12637 hp hkp hH))
  have h_loc_2611 : p ∉ d.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
  simp only [h_loc_2611, ite_false]
  have hcop : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
  by_cases hsq : combinatorial_bound n d k < p ^ 2
  · have := factorization_count_le_factorial_bound hn hp hcop hy h_loc_3057 hsq
    omega
  · have := factorization_count_le_add_prime_product hn hp hpd (Nat.le_sqrt'.2 (not_lt.1 hsq))
    omega
end Corollaries_1
