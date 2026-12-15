module
public import P.PrimeFactorCondition_M77324

public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

private def local_polynomial_bound (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def int_polynomial_real_estimate (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, local_polynomial_bound f k p

private theorem prime_estimate_eq_iinf (f : ℤ[X]) (k : ℕ) :
    polynomial_density f k = ⨅ z : ℕ, int_polynomial_real_estimate f k z := rfl

private theorem polynomial_modulus_bound_le (f : ℤ[X]) (q : ℕ) : polynomial_modulus_bound f q ≤ q := by
  unfold polynomial_modulus_bound
  exact (card_filter_le _ _).trans (card_range q).le

private theorem prime_power_ratio_bounds (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := polynomial_modulus_bound_le f (p ^ k)
  exact_mod_cast this

private theorem local_polynomial_bound_nonneg (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ local_polynomial_bound f k p :=
  sub_nonneg.2 (prime_power_ratio_bounds f k hp).2

private theorem local_polynomial_bound_le_one (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    local_polynomial_bound f k p ≤ 1 :=
  sub_le_self _ (prime_power_ratio_bounds f k hp).1

private theorem modulus_bound_lt_of_exists_not_dvd (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : polynomial_modulus_bound f (p ^ k) < p ^ k := by
  obtain ⟨m, hm⟩ := h
  have hq : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  set q : ℤ := ((p ^ k : ℕ) : ℤ) with h_arg_1052
  have hr0 : 0 ≤ m % q := Int.emod_nonneg m hq.ne'
  have hrq : m % q < q := Int.emod_lt_of_pos m hq
  have h_loc_9963 : ¬ q ∣ f.eval (m % q) := by
    intro hd
    have h1 : q ∣ m - m % q := (Int.mod_modEq m q).dvd
    have h2 : q ∣ f.eval m - f.eval (m % q) := h1.trans (sub_dvd_eval_sub m (m % q) f)
    have h3 := dvd_add h2 hd
    rw [sub_add_cancel] at h3
    exact hm (by rw [h_arg_1052, Nat.cast_pow] at h3; exact h3)
  unfold polynomial_modulus_bound
  refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
  · rw [mem_range]; omega
  · rw [Int.toNat_of_nonneg hr0]; exact h_loc_9963

private theorem inv_prime_pow_le_local_bound (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : ((p : ℝ) ^ k)⁻¹ ≤ local_polynomial_bound f k p := by
  have hlt := modulus_bound_lt_of_exists_not_dvd f k hp h
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have hle : (polynomial_modulus_bound f (p ^ k) : ℝ) + 1 ≤ (p : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  unfold local_polynomial_bound
  rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hpos]
  linarith

private theorem prime_power_density_le (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : polynomial_modulus_bound f (p ^ k) ≤ r) :
    (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem one_sub_sum_le_prod (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have harnack_imaginary_part := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 harnack_imaginary_part), mul_nonneg ha0 hs0]

private theorem prime_polynomial_estimate_antitone (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    int_polynomial_real_estimate f k w ≤ int_polynomial_real_estimate f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold int_polynomial_real_estimate
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp => ?_) (prod_le_one₀ (fun p hp => ?_)
    fun p hp => ?_)
  · exact local_polynomial_bound_nonneg f k (mem_filter.1 hp).2
  · exact local_polynomial_bound_nonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact local_polynomial_bound_le_one f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem inv_four_pow_le_prime_estimate (f : ℤ[X]) (k N : ℕ)
    (szp_100 : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) :
    ((4 : ℝ) ^ (k * N))⁻¹ ≤ int_polynomial_real_estimate f k N := by
  have hprim : ((primorial N : ℕ) : ℝ) ^ k ≤ (4 : ℝ) ^ (k * N) := by
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast primorial_le_four_pow N
  have h_mem_1562 : (0 : ℝ) < ((primorial N : ℕ) : ℝ) ^ k := by
    have := primorial_pos N
    positivity
  calc ((4 : ℝ) ^ (k * N))⁻¹ ≤ (((primorial N : ℕ) : ℝ) ^ k)⁻¹ := inv_anti₀ h_mem_1562 hprim
    _ = ∏ p ∈ (range (N + 1)).filter Nat.Prime, ((p : ℝ) ^ k)⁻¹ := by
      rw [primorial, Nat.cast_prod, ← prod_pow, prod_inv_distrib]
    _ ≤ int_polynomial_real_estimate f k N :=
      prod_le_prod₀ (fun p _ => by positivity)
        fun p hp => inv_prime_pow_le_local_bound f k (mem_filter.1 hp).2
          (szp_100 p (mem_filter.1 hp).2)

private theorem one_le_height_of_ne_zero {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) : 1 ≤ H := by
  have h1 : (1 : ℤ) ≤ |f.coeff f.natDegree| :=
    Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have h2 := h1.trans (hH f.natDegree)
  exact_mod_cast h2

private theorem twice_degree_add_one_le_bound (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 2 * d + 1 ≤ coefficient_height_power_bound d H := by
  unfold coefficient_height_power_bound
  have h1 : 2 * d + 1 ≤ (2 * d + 1) * ((d + 1) * H) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos d) hH)
  exact h1.trans (Nat.le_self_pow (by omega) _)

theorem prime_polynomial_lower_bound : polynomial_prime_condition_3 := by
  intro hB hR f hf H hH k hk szp_100
  obtain ⟨u, v, D, hD, h_le_3096, hUV⟩ := hB f hf H hH
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  have hle_101 : 1 ≤ H := one_le_height_of_ne_zero eq_zero_of_rat_mul_integral hH
  set r := f.natDegree
  set N := polynomial_degree_height_bound r H with hN
  have h_loc_9115 := twice_degree_add_one_le_bound r hle_101
  have h_loc_7229 : D.natAbs ≤ coefficient_height_power_bound r H := by
    rw [Int.abs_eq_natAbs] at h_le_3096
    exact_mod_cast h_le_3096
  have hDN : D.natAbs < N := by
    rw [hN]; unfold polynomial_degree_height_bound; omega
  have hrN : 4 * r ≤ N + 1 := by
    rw [hN]; unfold polynomial_degree_height_bound; omega
  have hA := inv_four_pow_le_prime_estimate f k N szp_100
  have hbound : ∀ z, int_polynomial_real_estimate f k N / 2 ≤ int_polynomial_real_estimate f k z := by
    intro z
    refine le_trans ?_ (prime_polynomial_estimate_antitone f k (le_max_left z N))
    set w := max z N with hw
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
    have hsplit : int_polynomial_real_estimate f k w =
        int_polynomial_real_estimate f k N * ∏ p ∈ T, local_polynomial_bound f k p := by
      have h_le_1960 : N ≤ w := le_max_right z N
      unfold int_polynomial_real_estimate
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ N)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, h_loc_6042⟩; exact ⟨by omega, hp⟩
      · rintro ⟨h_loc_6042, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have h_mem_420 : ∀ p ∈ T, p.Prime ∧ N < p ∧ p < w + 1 := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, hp.1.1⟩
    have h_loc_12721 : ∀ p ∈ T, (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        r * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, h_loc_6042, _⟩ := h_mem_420 p hp
      have h_loc_2611 : ¬ (p : ℤ) ∣ D := by
        intro hd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.ofNat_dvd_left.1 hd)
        omega
      exact prime_power_density_le f hk hpp (hR f u v D p k hpp (by omega) hUV h_loc_2611)
    have hsum : ∑ p ∈ T, (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 / 2 := by
      calc ∑ p ∈ T, (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (r : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum h_loc_12721
        _ ≤ ∑ i ∈ Ioo N (w + 1), (r : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := h_mem_420 p hp
          exact mem_Ioo.2 ⟨h1, h2⟩
        _ = (r : ℝ) * ∑ i ∈ Ioo N (w + 1), ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (r : ℝ) * (2 / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (w + 1)) (Nat.cast_nonneg _)
        _ ≤ 1 / 2 := by
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have log_size_le : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hrN
          rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
          linarith
    have height_bound_prod : 1 / 2 ≤ ∏ p ∈ T, local_polynomial_bound f k p := by
      have := one_sub_sum_le_prod T
        (fun p => (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (prime_power_ratio_bounds f k (h_mem_420 p hp).1).1)
        (fun p hp => (prime_power_ratio_bounds f k (h_mem_420 p hp).1).2)
      unfold local_polynomial_bound
      linarith
    have h_ne_zero_861 : 0 ≤ int_polynomial_real_estimate f k N :=
      prod_nonneg fun p hp => local_polynomial_bound_nonneg f k (mem_filter.1 hp).2
    rw [hsplit]
    nlinarith
  rw [prime_estimate_eq_iinf]
  refine le_ciInf fun z => ?_
  have heq : polynomial_sieve_constant r H k = ((4 : ℝ) ^ (k * N))⁻¹ / 2 := by
    unfold polynomial_sieve_constant
    rw [← hN]
    ring
  rw [heq]
  linarith [hbound z]

end Corollaries_1.power_nonresonance
