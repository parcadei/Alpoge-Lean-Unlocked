module
public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Finset
open scoped Nat

private theorem sum_shifted_negative_powers_le_twelve (K : ℕ) :
    ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(13 : ℝ) / 12)) (Set.Icc 1 (1 + K)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have h := hanti.sum_le_integral
  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => ?_⟩)] at h
  · have hpos : 0 ≤ ((1 : ℝ) + K) ^ (-(13 : ℝ) / 12 + 1) := by positivity
    calc ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12)
        = ∑ i ∈ range K, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(13 : ℝ) / 12) := by
          refine sum_congr rfl fun i _ => ?_
          push_cast
          ring_nf
      _ ≤ _ := h
      _ ≤ 12 := by
          rw [Real.one_rpow, div_le_iff_of_neg (by norm_num)]
          linarith
  · rcases Set.mem_uIcc.1 h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private theorem sum_large_negative_powers_le_twelve (S : Finset ℕ) :
    ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  calc ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12)
      ≤ ∑ p ∈ Ico 2 (S.sup id + 2), (p : ℝ) ^ (-(13 : ℝ) / 12) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        obtain ⟨hpS, five_le_prime_1⟩ := mem_filter.1 hp
        have hle : p ≤ S.sup id := le_sup (f := id) hpS
        rw [mem_Ico]
        omega
    _ = ∑ i ∈ range (S.sup id), ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) := by
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact sum_congr rfl fun i _ => by rw [add_comm]
    _ ≤ 12 := sum_shifted_negative_powers_le_twelve _

private noncomputable def counting_weight (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  |arithmetic_count_weight f n| * (n : ℝ) ^ ((1 : ℝ) / 36)

private theorem prime_product_one (hmul : arithmetic_count_weight_multiplicativity) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : prime_family_bound_spec f) : counting_weight f 1 = 1 := by
  simp [counting_weight, (hmul f hf).2.1]

private theorem prime_weight_mul_of_coprime (hmul : arithmetic_count_weight_multiplicativity) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : prime_family_bound_spec f) {m n : ℕ} (hmn : m.Coprime n) :
    counting_weight f (m * n) = counting_weight f m * counting_weight f n := by
  simp only [counting_weight, (hmul f hf).2.2 m n hmn, abs_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

private theorem prime_weight_eq_factorization_prod (hmul : arithmetic_count_weight_multiplicativity) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : prime_family_bound_spec f) {n : ℕ} (hn : n ≠ 0) :
    counting_weight f n = n.factorization.prod fun p e => counting_weight f (p ^ e) :=
  Nat.multiplicative_factorization _ (fun _ _ h => prime_weight_mul_of_coprime hmul hf h)
    (prime_product_one hmul hf) hn

private theorem prime_power_weight_exp_bound (h_loc_3113 : prime_count_condition_2) (h_mem_1045 : small_prime_weight_series_bounds)
    (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ range E, counting_weight f (p ^ e) ≤
      (if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
        Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) := by
  simp only [counting_weight, Nat.cast_pow]
  rcases eq_or_ne p 2 with rfl | h2
  · simpa using (h_mem_1045 f 2 (Or.inl rfl)).2.2 E
  rcases eq_or_ne p 3 with rfl | h3
  · simpa using (h_mem_1045 f 3 (Or.inr rfl)).2.2 E
  have h5 : 5 ≤ p := by
    by_contra h
    interval_cases p <;> first | omega | norm_num at hp
  simp only [h2, h3, h5, ite_false, ite_true, one_mul]
  refine ((h_loc_3113 f p hp h5).2 E).trans ?_
  linarith [Real.add_one_le_exp (20 * (p : ℝ) ^ (-(13 : ℝ) / 12))]

theorem prime_weight_product_bound : prime_finset_criterion := by
  intro hmul height_ratio_le h_loc_3113 h_mem_1045 f hf N
  have hN : N ! ≠ 0 := Nat.factorial_ne_zero N
  have hsub : Icc 1 N ⊆ (N !).divisors := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    exact Nat.mem_divisors.2 ⟨Nat.dvd_factorial h1 h2, hN⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp 240 ≤ 3 ^ 240 := by
    rw [show (240 : ℝ) = (240 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 240
  have h_loc_21127 : ∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1) ≤ 2 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have h_mem_1240 : ∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1) ≤ 3 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have hsum : ∑ p ∈ (N !).primeFactors, (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) ≤ 12 :=
    (sum_filter _ _).symm.le.trans (sum_large_negative_powers_le_twelve _)
  calc ∑ n ∈ Icc 1 N, |arithmetic_count_weight f n| * (n : ℝ) ^ ((1 : ℝ) / 36)
      ≤ ∑ n ∈ (N !).divisors, counting_weight f n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ p ∈ (N !).primeFactors,
          ∑ e ∈ range ((N !).factorization p + 1), counting_weight f (p ^ e) := by
        rw [← height_ratio_le ℝ (fun p e => counting_weight f (p ^ e))
          (fun _ => by simpa using prime_product_one hmul hf) _ hN]
        exact sum_congr rfl fun n hn =>
          prime_weight_eq_factorization_prod hmul hf (Nat.pos_of_mem_divisors hn).ne'
    _ ≤ ∏ p ∈ (N !).primeFactors, ((if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
          Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by unfold counting_weight; positivity)
          fun _ hp => prime_power_weight_exp_bound h_loc_3113 h_mem_1045 f (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1)) *
          (∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1)) *
          Real.exp (20 * ∑ p ∈ (N !).primeFactors,
            (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) := by
        rw [prod_mul_distrib, prod_mul_distrib, mul_sum, Real.exp_sum]
    _ ≤ 2 ^ 17 * 3 ^ 17 * Real.exp (20 * 12) := by
        gcongr
    _ ≤ prime_threshold := by
        rw [prime_threshold, show (20 : ℝ) * 12 = 240 by norm_num]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (6 : ℝ) ^ 17 = 2 ^ 17 * 3 ^ 17 by norm_num]
        gcongr

end Corollaries_1.ConductorCount_1
