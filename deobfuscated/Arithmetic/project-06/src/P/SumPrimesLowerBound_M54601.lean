module
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace Nat

private lemma log_le_div_add_log {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x / c + Real.log c := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / c from _root_.div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

private lemma theta_sub_eq_sum_log_primes {M L : ℕ} (h : M ≤ L) :
    Chebyshev.theta L - Chebyshev.theta M =
      ∑ l ∈ (Finset.Ioc M L).filter Nat.Prime, Real.log l := by
  simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) h]
  ring

theorem sum_primes_lower_bound {L : ℕ} (hL : 2 ^ 40 ≤ L) :
    (L : ℝ) ^ 2 / (64 * Real.log L) ≤ ∑ l ∈ (Finset.Ioc (L / 8) L).filter Nat.Prime, (l : ℝ) := by
  have hML : L / 8 ≤ L := Nat.div_le_self _ _
  have h_le_3513 : (L / 8) * 8 ≤ L := by omega
  have h_lt_1061 : L < (L / 8 + 1) * 8 := by omega
  have hLr : (2 : ℝ) ^ 40 ≤ L := by exact_mod_cast hL
  have h_loc_11313 : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hLr
  have h_loc_8655 : 0 < Real.log L := Real.log_pos (lt_of_lt_of_le (by norm_num) hLr)
  have h_loc_9145 : ((L / 8 : ℕ) : ℝ) * 8 ≤ L := by exact_mod_cast h_le_3513
  have key : (L : ℝ) / 8 * (Chebyshev.theta L - Chebyshev.theta (L / 8 : ℕ)) ≤
      Real.log L * ∑ l ∈ (Finset.Ioc (L / 8) L).filter Nat.Prime, (l : ℝ) := by
    rw [theta_sub_eq_sum_log_primes hML, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hl
    obtain ⟨⟨hlo, hhi⟩, hp⟩ := hl
    have h_loc_19093 : L < l * 8 := lt_of_lt_of_le h_lt_1061 (by omega)
    have h_loc_12665 : (L : ℝ) < l * 8 := by exact_mod_cast h_loc_19093
    have h_loc_9606 : (0 : ℝ) < l := by exact_mod_cast hp.pos
    have hle_124 : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have h_le_6259 : Real.log l ≤ Real.log L := Real.log_le_log h_loc_9606 (by exact_mod_cast hhi)
    nlinarith
  have hdiff : (L : ℝ) / 8 ≤ Chebyshev.theta L - Chebyshev.theta (L / 8 : ℕ) := by
    have hlo := Chebyshev.theta_ge L
    have height_linear_forms_le := Chebyshev.theta_le_log4_mul_x (x := ((L / 8 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have h_le_4077 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h_loc_356 : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
    have h_le_638 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h_le_4890 : 1 / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [one_div, Real.log_inv] at h
      linarith
    set s := √(L : ℝ) with hs
    have hss : s ^ 2 = L := Real.sq_sqrt h_loc_11313.le
    have h_loc_7154 : (2 : ℝ) ^ 20 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
    have h_lt_710 : 0 < s := lt_of_lt_of_le (by norm_num) h_loc_7154
    have h_loc_23497 : Real.log L = 2 * Real.log s := by
      rw [hs, Real.log_sqrt h_loc_11313.le]; ring
    have hs1 := log_le_div_add_log h_lt_710 (show (0 : ℝ) < 1024 by norm_num)
    have coefficient_norm_4 := log_le_div_add_log (show (0 : ℝ) < L + 1 by linarith)
      (show (0 : ℝ) < 1024 by norm_num)
    have hsL : 2 * s * Real.log L ≤ 2 * s * (s / 512 + 20 * Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [h_loc_23497]; linarith
    have h_loc_3176 : (2 : ℝ) ^ 20 * s ≤ s ^ 2 := by nlinarith
    rw [h_le_4077] at height_linear_forms_le
    rw [h_loc_356] at hs1 coefficient_norm_4
    have f1 : 2 * Real.log 2 * ((L / 8 : ℕ) : ℝ) ≤ Real.log 2 * L / 4 := by nlinarith
    have f2 : (L : ℝ) / 2 ≤ L * Real.log 2 := by nlinarith
    have map_ring_bifiltration_exp_mul_exp : s * Real.log 2 ≤ s := by nlinarith
    have lie_bracket_matrix_intertwine : 2 * s * (s / 512 + 20 * Real.log 2) = s ^ 2 / 256 + 40 * (s * Real.log 2) := by ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Nat
