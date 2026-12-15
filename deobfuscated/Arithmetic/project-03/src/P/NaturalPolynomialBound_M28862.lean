module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

namespace w_arith.Roth_1

theorem natural_polynomial_bound_1 : iterate_weight_inequality_condition := by
  intro n r v hn hr hnr wed_100
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h_loc_21909 : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : iterate_weight_profile_1 r v = 1 := by rw [iterate_weight_profile_1, if_pos h]
    have he : valuation_exponent_quotient r v = v := by rw [valuation_exponent_quotient, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, h_arg_1200⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : iterate_weight_profile_1 r v = k := by rw [iterate_weight_profile_1, if_neg (not_le.mpr h), h_arg_1200]
    have hdm : r * k + v % r = v := by rw [h_arg_1200]; exact Nat.div_add_mod v r
    have orbit_height : v % r < r := Nat.mod_lt v (by omega)
    have h_loc_5812 : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [h_arg_1200]; exact (Nat.le_div_iff_mul_le (by omega)).2 h_loc_5812
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : valuation_exponent_quotient r v = r := by
      rw [valuation_exponent_quotient, hk]
      have matrix_comparison_of_local_data : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul matrix_comparison_of_local_data).2 hhi)
      · exact (Nat.le_div_iff_mul_le matrix_comparison_of_local_data).2 hlo
    have hrv : r ≤ v := by nlinarith
    have stable_subspace_of_commuting_span : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, stable_subspace_of_commuting_span, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast orbit_height
    have h_loc_11030 : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h_loc_22453 : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left h_loc_22453 (by linarith : (0 : ℝ) ≤ n)]
    nlinarith

end w_arith.Roth_1
