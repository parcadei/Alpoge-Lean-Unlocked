module
public import P.ExistsUniformProgressionLengthBound_M87168
public import P.RadicalLowerBoundOfCoprime_M41898

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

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

private lemma two_le_finite_count {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ combinatorial_count_bound n d k := by
  have hdvd : n + 1 * d ∣ combinatorial_count_bound n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd (finite_count_bound_pos d k hn) hdvd
  omega

private lemma progression_parameters_bounded (hF : separable_polynomial_radical_lower_bound) (k : ℕ) :
    ∃ B : ℕ, ∀ n d y l : ℕ, admissible_counting_parameters n d k y l → (5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) → n ≤ B ∧ d ≤ B := by
  obtain ⟨c, hc, hcb⟩ := radical_lower_bound_of_coprime hF k k (ε := 1 / 4) (by norm_num)
  refine ⟨⌈((k : ℝ) ^ k / c) ^ 4⌉₊, fun n d y l h exists_compatible_local_transform => ?_⟩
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
  have hei_109 := hcb (Finset.range k) subset_rfl (Finset.card_range k) n d hn hd hnd
  have height_bound_prod : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [height_bound_prod, radical_pow_2 y hlo_200, ← Nat.cast_max, ← hm] at hei_109
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := finite_count_bound_pos d k hn
      rw [hy, h0, zero_pow hlo_200] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (naturalRadical_1 y : ℝ) ≤ y := by exact_mod_cast radical_le_self_2 hypos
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
  have hchain : c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ y := le_trans hei_109 hyR
      _ ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := h_loc_15048
      _ = (k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le val_151 h_loc_22939) (by positivity)
      _ = (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add h_lt_203]
    congr 1
    ring
  have h_le_6844 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_loc_23855 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hq : c * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4))
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_6844 hc.le) hpos.le
        _ = c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := by rw [hsplit]; ring
        _ ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have h_le_1907 : (m : ℝ) ≤ ((k : ℝ) ^ k / c) ^ 4 := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact hq
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow h_lt_203.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k / c) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h_le_1496 : m ≤ ⌈((k : ℝ) ^ k / c) ^ 4⌉₊ := by
    have := le_trans h_le_1907 (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_le_1496, ((le_max_right n d).trans_eq hm.symm).trans h_le_1496⟩

theorem finite_arithmetic_tuples (hF : separable_polynomial_radical_lower_bound) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | admissible_counting_parameters t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  obtain ⟨k₀, hk₀⟩ := exists_uniform_progression_length_bound hF
  choose B hB using progression_parameters_bounded hF
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ Finset.range k₀, B k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (k₀ * D) ^ k₀ := ⟨_, rfl⟩
  refine ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
    ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
      (Set.finite_Iic (X + k₀ + D)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, exists_compatible_local_transform⟩
  dsimp only at h exists_compatible_local_transform
  have hk : k < k₀ := hk₀ n d k y l h
  obtain ⟨hnB, h_loc_15222⟩ := hB k n d y l h exists_compatible_local_transform
  have hBD : B k ≤ D := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := h_loc_15222.trans hBD
  obtain ⟨form_nonneg_of_mem, has_matrix_derivative_at_ratio, -, hl, hy⟩ := h
  have hlo_200 : l ≠ 0 := by omega
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := by rcases exists_compatible_local_transform with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy, hX]
    calc combinatorial_count_bound n d k ≤ (k * max n d) ^ k := finite_count_le_pow n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have h_le_2847 : 2 ≤ y ^ l := hy ▸ two_le_finite_count form_nonneg_of_mem has_matrix_derivative_at_ratio valuation_condition_of_analytic_hypotheses
  have h_loc_21959 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow hlo_200] at h_le_2847
    · exact h
  have h_loc_20036 : y ≤ X := (Nat.le_self_pow hlo_200 y).trans hP
  have h_diff_62 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_loc_21959 l).trans hP)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end Corollaries_1
