module

public import P.FiniteMeasureCondition_M74365
import Mathlib.NumberTheory.LSeries.Dirichlet

public section

namespace Corollaries_1.PrimeWeights_3

open ArithmeticFunction

private noncomputable def dirichlet_weight (n : ℕ) : ℝ := (moebius n : ℝ) / (n : ℝ) ^ 10

private lemma l_series_one_at_ten : LSeries 1 10 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 10 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    simp

private lemma l_series_moebius_at_ten :
    LSeries (fun n => (moebius n : ℂ)) 10 = ((∑' n, dirichlet_weight n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dirichlet_weight]
  · rw [LSeries.term_of_ne_zero hn, dirichlet_weight]
    push_cast
    simp

private lemma tsum_inverse_tenth_powers : ∑' n : ℕ, 1 / (n : ℝ) ^ 10 = prime_measure_scale_1 := by
  rw [(Real.summable_one_div_nat_pow.2 (by norm_num)).tsum_eq_zero_add, prime_measure_scale_1]
  simp

private lemma zeta_mul_moebius_sum_eq_one : prime_measure_scale_1 * ∑' n, dirichlet_weight n = 1 := by
  have h := LSeries_one_mul_Lseries_moebius (s := 10) (by norm_num)
  rw [l_series_one_at_ten, l_series_moebius_at_ten, tsum_inverse_tenth_powers] at h
  exact_mod_cast h


private lemma abs_lseries_term_le_inv_pow (n : ℕ) : |dirichlet_weight n| ≤ 1 / (n : ℝ) ^ 10 := by
  rw [dirichlet_weight, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 10)]
  gcongr
  exact_mod_cast abs_moebius_le_one

private lemma summable_lseries_terms : Summable dirichlet_weight :=
  (Real.summable_one_div_nat_pow.2 (by norm_num)).of_norm_bounded abs_lseries_term_le_inv_pow

private lemma inverse_tenth_le_ninth_difference {e : ℝ} (he : 0 < e) :
    1 / (e + 1) ^ 10 ≤ 1 / e ^ 9 - 1 / (e + 1) ^ 9 := by
  have key : e ^ 9 * (e + 2) ≤ (e + 1) ^ 10 := by
    have : (e + 1) ^ 10 = e ^ 9 * (e + 2) + (8 * e ^ 9 + 45 * e ^ 8 + 120 * e ^ 7 + 210 * e ^ 6 +
        252 * e ^ 5 + 210 * e ^ 4 + 120 * e ^ 3 + 45 * e ^ 2 + 10 * e + 1) := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [pow_pos he 9, pow_pos (by linarith : (0 : ℝ) < e + 1) 9]

private lemma sum_inverse_tenth_tail_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10
      ≤ ∑ k ∈ Finset.range N, (1 / ((M : ℝ) + k) ^ 9 - 1 / ((M : ℝ) + (k + 1 : ℕ)) ^ 9) := by
        refine Finset.sum_le_sum fun k _ => ?_
        push_cast
        rw [show (k : ℝ) + (M + 1) = M + k + 1 by ring, show (M : ℝ) + (k + 1) = M + k + 1 by ring]
        exact inverse_tenth_le_ninth_difference (by positivity)
    _ = 1 / (M : ℝ) ^ 9 - 1 / ((M : ℝ) + N) ^ 9 := by
        rw [Finset.sum_range_sub' (fun k : ℕ => 1 / ((M : ℝ) + k) ^ 9)]
        simp
    _ ≤ 1 / (M : ℝ) ^ 9 := sub_le_self _ (by positivity)

private lemma abs_moebius_tail_le {M : ℕ} (hM : 1 ≤ M) :
    |∑' k, dirichlet_weight (k + (M + 1))| ≤ 1 / (M : ℝ) ^ 9 := by
  have hb : Summable fun k : ℕ => 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 10) (M + 1)).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
  have ha : Summable fun k => dirichlet_weight (k + (M + 1)) :=
    (summable_nat_add_iff (f := dirichlet_weight) (M + 1)).2 summable_lseries_terms
  have h_le_6898 : ∑' k : ℕ, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) (sum_inverse_tenth_tail_le hM)
  have hab (k : ℕ) := abs_le.1 (abs_lseries_term_le_inv_pow (k + (M + 1)))
  rw [abs_le]
  constructor
  · have := hb.neg.tsum_le_tsum (fun k => (hab k).1) ha
    rw [tsum_neg] at this
    linarith
  · linarith [ha.tsum_le_tsum (fun k => (hab k).2) hb]

theorem l_series_finset_bound : finite_measure_condition_10 := by
  intro M hM
  have hS : 1 / prime_measure_scale_1 = ∑' n, dirichlet_weight n :=
    (eq_one_div_of_mul_eq_one_right zeta_mul_moebius_sum_eq_one).symm
  have hsplit := summable_lseries_terms.sum_add_tsum_nat_add (M + 1)
  have h_loc_14752 : ∑ d ∈ Finset.Icc 1 M, (moebius d : ℝ) / (d : ℝ) ^ 10 =
      ∑ d ∈ Finset.range (M + 1), dirichlet_weight d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp [dirichlet_weight]
    rfl
  rw [h_loc_14752, hS, ← hsplit, sub_add_cancel_left, abs_neg]
  exact abs_moebius_tail_le hM

end Corollaries_1.PrimeWeights_3
