module
public import P.BinaryFormPowerLeRadicalMul_M99394

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Polynomial

def finite_polynomial_bound (k c : ℕ) : ℕ := (k ^ k * c) ^ 4

theorem polynomial_threshold_monotone (k : ℕ) : Monotone (finite_polynomial_bound k) := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 4

private lemma primrec_nat_pow_4 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_polynomial_threshold : Primrec₂ finite_polynomial_bound :=
  primrec_nat_pow_4.comp (Primrec.nat_mul.comp (primrec_nat_pow_4.comp Primrec.fst Primrec.fst) Primrec.snd)
    (Primrec.const 4)

private lemma radical_pow_2 (y : ℕ) {l : ℕ} (hl : l ≠ 0) : naturalRadical_1 (y ^ l) = naturalRadical_1 y := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_pow y hl]

private lemma radical_le_self_2 {y : ℕ} (hy : 0 < y) : naturalRadical_1 y ≤ y :=
  Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)

private lemma finite_count_le_pow (n d k : ℕ) : combinatorial_count_bound n d k ≤ (k * max n d) ^ k := by
  unfold combinatorial_count_bound
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma finite_count_bound_pos {n : ℕ} (d k : ℕ) (hn : 0 < n) : 0 < combinatorial_count_bound n d k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)

theorem parameters_le_polynomial_threshold {K : ℕ → ℕ → ℕ → ℕ} (hK : joint_polynomial_bound_condition K) {n d k y l : ℕ}
    (h : admissible_counting_parameters n d k y l) (exists_compatible_local_transform : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ finite_polynomial_bound k (K k (k ^ k) 3) ∧ d ≤ finite_polynomial_bound k (K k (k ^ k) 3) := by
  set c : ℕ := K k (k ^ k) 3 with h_arg_12545
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = max n d := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hn ((le_max_left n d).trans_eq hm.symm)
  have h_loc_23855 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_lt_203 : (0 : ℝ) < m := by linarith
  have h_loc_16046 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hlo_200 : l ≠ 0 := by omega
  have val_151 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hei_109 := binary_form_power_le_radical_mul hK k 3 (s := Finset.range k) subset_rfl hn hnd
  rw [Finset.card_range] at hei_109
  have height_bound_prod : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [height_bound_prod, radical_pow_2 y hlo_200, ← Nat.cast_max, ← hm, ← h_arg_12545] at hei_109
  have neg_three_quarters_lt_im : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  rw [neg_three_quarters_lt_im] at hei_109
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := finite_count_bound_pos d k hn
      rw [hy, h0, zero_pow hlo_200] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (naturalRadical_1 y : ℝ) ≤ y := by exact_mod_cast radical_le_self_2 hypos
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_le_7605 : y ^ l ≤ (k * m) ^ k := by rw [← hy, hm]; exact finite_count_le_pow n d k
  have h_loc_17623 : (y : ℝ) ^ l ≤ ((k : ℝ) * m) ^ k := by exact_mod_cast h_le_7605
  have h_loc_15048 : (y : ℝ) ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
    calc (y : ℝ) = ((y : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) hlo_200).symm
      _ ≤ (((k : ℝ) * m) ^ k) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h_loc_17623 (by positivity)
      _ = ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  have h_loc_22939 : (k : ℝ) / l ≤ k := div_le_self (Nat.cast_nonneg k) (by linarith)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 : ℝ) / 4 ≤ (k : ℝ) - 2 - 1 / 4 - k / l := by
    rcases exists_compatible_local_transform with h5 | ⟨h4, h3⟩
    · have h_loc_13162 : (5 : ℝ) ≤ k := by exact_mod_cast h5
      have : (k : ℝ) / l ≤ k / 2 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) h_loc_16046
      linarith
    · have h_loc_1005 : (3 : ℝ) ≤ l := by exact_mod_cast h3
      have h_loc_6363 : (k : ℝ) = 4 := by exact_mod_cast h4
      have : (k : ℝ) / l ≤ k / 3 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) h_loc_1005
      rw [h_loc_6363] at this ⊢
      linarith
  have hchain : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ c * naturalRadical_1 y := hei_109
      _ ≤ c * y := mul_le_mul_of_nonneg_left hyR hc0
      _ ≤ c * ((k : ℝ) * m) ^ ((k : ℝ) / l) := mul_le_mul_of_nonneg_left h_loc_15048 hc0
      _ = c * ((k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ c * ((k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le val_151 h_loc_22939) (by positivity)) hc0
      _ = (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]; ring
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add h_lt_203]
    congr 1
    ring
  have h_le_6844 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_loc_23855 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hq : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k * c := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
            mul_le_mul_of_nonneg_left h_le_6844 hpos.le
        _ = (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := hsplit.symm
        _ ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have h_le_1907 : (m : ℝ) ≤ ((k : ℝ) ^ k * c) ^ 4 := by
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow h_lt_203.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k * c) ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
  have h_le_1496 : m ≤ finite_polynomial_bound k c := by
    unfold finite_polynomial_bound
    exact_mod_cast h_le_1907
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_le_1496, ((le_max_right n d).trans_eq hm.symm).trans h_le_1496⟩

end Corollaries_1
