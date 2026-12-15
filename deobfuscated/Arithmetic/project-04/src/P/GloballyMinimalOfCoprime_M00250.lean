module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 Real WeierstrassCurve

private lemma exists_int_of_coprime_integral_products {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma globally_minimal_of_coprime (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : IsGloballyMinimal_1 W := by
  intro C W' hW'
  have hΔ : ((W'.Δ : ℤ) : ℚ) = C.u⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    simpa [baseChange, map_Δ, variableChange_Δ] using this
  have hc : ((W'.c₄ ^ 3 : ℤ) : ℚ) = C.u⁻¹ ^ 12 * ((W.c₄ ^ 3 : ℤ) : ℚ) := by
    have := congrArg (fun V : WeierstrassCurve ℚ ↦ V.c₄ ^ 3) hW'
    simp only [baseChange, map_c₄, variableChange_c₄, algebraMap_int_eq, eq_intCast] at this
    push_cast
    rw [this, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨k, hk⟩ := exists_int_of_coprime_integral_products (h.pow_right (n := 3)) hΔ.symm hc.symm
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    simp at hk
  have h_loc_10200 : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [h_loc_10200, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs matrix_comparison_of_local_data)

private lemma conductor_eq_radical_of_coprime {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    weierstrass_conductor_1 W = naturalRadical_1 W.Δ.natAbs := by
  unfold weierstrass_conductor_1 integer_pair_size naturalRadical_1
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_loc_1467 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_loc_1467 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma j_invariant_base_change (W : WeierstrassCurve ℤ) :
    jInv_1 (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [jInv_1, baseChange, map_c₄, map_Δ]

private lemma log_six_le_three_log_two : log 6 ≤ 3 * log 2 := by
  calc log 6 ≤ log (2 ^ 3) := log_le_log (by norm_num) (by norm_num)
    _ = 3 * log 2 := by rw [log_pow]; norm_num

private lemma log_weierstrass_bound {k : ℕ} (hk : 1 ≤ k) :
    log (scaled_thirteenth_power_bound k : ℝ) = 1800 * log 2 + 13 * log k := by
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := by positivity
  rw [scaled_thirteenth_power_bound, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  norm_num

theorem weierstrass_count_bound : uniform_weierstrass_condition := by
  intro hP hR k hk hG W p hΔ hcop hN hp h_le_6195
  by_contra h_loc_15676
  have h_ne_zero_170 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have h_loc_23654 := hR ℚ (W.baseChange ℚ) p h_ne_zero_170 hp (by omega) h_loc_15676
  obtain ⟨h_loc_1568, h_loc_19600⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← j_invariant_base_change] at h_loc_1568 h_loc_19600
  rw [← conductor_eq_radical_of_coprime hcop] at h_loc_1568
  have h_loc_18029 := hG W hΔ (globally_minimal_of_coprime W hcop)
  set N := weierstrass_conductor_1 W
  set j := jInv_1 (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have h_le_1056 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast h_le_6195
    linarith
  have h_lt_1269 : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤
      6 ^ 12 * (k * (36 * (N : ℝ)) ^ (1 + 1 / 83 : ℝ)) ^ (6 / (1 - 5 * (1 / 83)) : ℝ) := by
    refine le_trans ?_ h_loc_18029
    rw [abs_pow]
    exact_mod_cast max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  have h_le_2254 := log_le_log h_lt_1269 hM
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at h_le_2254
  have h_loc_21707 : log (36 : ℝ) = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, log_pow]
    norm_num
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (6 / (1 - 5 * (1 / 83)) : ℝ) = 83 / 13 := by norm_num
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_21707] at h_le_2254
  have abv_100 := log_six_le_three_log_two
  have h_le_2297 : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have matrix_comparison_of_local_data : 0 ≤ log (k : ℝ) := log_nonneg val_151
  have h2 := log_two_gt_d9
  have hB : log N ≤ 1800 * log 2 + 13 * log k := by
    simp only [combined_arithmetic_bound, Nat.cast_ofNat] at h_loc_23654
    linarith [mul_le_mul_of_nonneg_right h_le_1056 hj0]
  have hlt : (scaled_thirteenth_power_bound k : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  have := log_lt_log (Nat.cast_pos.mpr (by unfold scaled_thirteenth_power_bound; positivity)) hlt
  rw [log_weierstrass_bound hk] at this
  exact this.not_ge hB

end Corollaries_1.WeierstrassArithmetic_3
