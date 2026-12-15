module
public import P.WeierstrassGrowthBound_M76998
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private lemma natural_radical_pos_1 (m : ℕ) : 0 < naturalRadical_1 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_le_log_four_add_log {n r : ℕ} (hr : 0 < r) (hn : n ≤ 4 * r) :
    log (n : ℝ) ≤ log 4 + log (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.log_mul (by norm_num) hr'.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

private lemma log_real_bound_eq (C : ℕ → ℕ) (n : ℕ) :
    log (weierstrass_growth_bound C n : ℝ) =
      (3 * (C (4 * n + 5) : ℝ) + 14) * log 3 + 2 * log (12 * (n : ℝ) + 18) := by
  unfold weierstrass_growth_bound
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma log_ratio_bounds (n : ℕ) :
    1 < log 3 ∧ log (1152 * π) ≤ 9 * log 2 + 2 * log 3 ∧
      log 2 + 2 * log 3 ≤ log (12 * (n : ℝ) + 18) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  · have h : log (1152 * π) ≤ log ((2 : ℝ) ^ 9 * 3 ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four])
    have e : log ((2 : ℝ) ^ 9 * 3 ^ 2) = 9 * log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rwa [e] at h
  · have h : log ((2 : ℝ) * 3 ^ 2) ≤ log (12 * (n : ℝ) + 18) :=
      Real.log_le_log (by positivity) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
    have e : log ((2 : ℝ) * 3 ^ 2) = log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rwa [e] at h

theorem weierstrass_real_estimate : real_curve_bound_1 := by
  intro hH C hC n a b c ha hb hab habc
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη]
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_lt_154 : 0 < η := by rw [hη]; positivity
  have h_le_3447 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨W, hΔ, stable_subspace_of_commuting_span, hN, hc⟩ := hH η h_lt_154 a b c ha hb hab habc
  have hh := hC (4 * n + 5) W hΔ stable_subspace_of_commuting_span
  have hlo_102 : (2 + η) * (1 / 2 + 1 / (((4 * n + 5 : ℕ) : ℝ) + 1)) = 1 + η := by
    rw [hη]
    push_cast
    field_simp
    ring
  have hε : η / (6 * (2 + η)) = 1 / (12 * (n : ℝ) + 18) := by
    rw [hη]
    field_simp
    ring
  have h_loc_9560 : log (η / (6 * (2 + η))) = -log (12 * (n : ℝ) + 18) := by
    rw [hε, one_div, Real.log_inv]
  rw [h_loc_9560, hε] at hc
  have h_loc_4558 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have h_le_4077 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  obtain ⟨h_loc_12444, hP, hL⟩ := log_ratio_bounds n
  have exc_100 := Real.log_two_lt_d9
  have h_loc_11107 := Real.log_two_gt_d9
  have hP0 : 0 ≤ log (1152 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have he0 : 0 ≤ 1 / (12 * (n : ℝ) + 18) := by positivity
  have he1 : 1 / (12 * (n : ℝ) + 18) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L := log (12 * (n : ℝ) + 18)
  set preserves_product_and_polynomial := 1 / 2 * log (1152 * π) + 1 / (12 * (n : ℝ) + 18) / 2 - 1 / 2 - 1 / 2 * -L
    with h_arg_14689
  have h_le_8301 : 0 ≤ preserves_product_and_polynomial := by rw [h_arg_14689]; linarith
  have h_le_4893 : (2 + η) * preserves_product_and_polynomial ≤ 3 * preserves_product_and_polynomial := mul_le_mul_of_nonneg_right (by linarith) h_le_8301
  have h_loc_14170 : (0 : ℝ) ≤ C (4 * n + 5) := (C (4 * n + 5)).cast_nonneg
  have mem_of_coeff_mem : (2 + η) * (C (4 * n + 5) : ℝ) ≤ 3 * (C (4 * n + 5) : ℝ) * log 3 := by
    nlinarith
  have h1 : (2 + η) * faltingsHeightInt_1 W ≤
      (1 + η) * log (weierstrass_conductor_1 W : ℝ) + (2 + η) * (C (4 * n + 5) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 2 + η)
    rw [mul_add, ← mul_assoc, hlo_102] at this
    exact this
  have h_le_5243 := log_le_log_four_add_log (natural_radical_pos_1 (a * b * c)) hN
  have h2 : (1 + η) * log (weierstrass_conductor_1 W : ℝ) ≤
      (1 + η) * (log 4 + log (naturalRadical_1 (a * b * c) : ℝ)) :=
    mul_le_mul_of_nonneg_left h_le_5243 (by linarith)
  have h4 : (1 + η) * log (4 : ℝ) ≤ 2 * log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_le_4077]; linarith)
  have h_loc_1568 : (0 : ℝ) < naturalRadical_1 (a * b * c) := by exact_mod_cast natural_radical_pos_1 _
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hK : (0 : ℝ) < (weierstrass_growth_bound C n : ℝ) := by
    unfold weierstrass_growth_bound
    positivity
  have h_loc_3471 : log (c : ℝ) ≤ log (weierstrass_growth_bound C n : ℝ) +
      log (naturalRadical_1 (a * b * c) : ℝ) * (1 + η) := by
    rw [log_real_bound_eq]
    nlinarith
  rw [Real.rpow_def_of_pos h_loc_1568]
  calc (c : ℝ) = exp (log c) := (Real.exp_log hcpos).symm
    _ ≤ exp (log (weierstrass_growth_bound C n : ℝ) + log (naturalRadical_1 (a * b * c) : ℝ) * (1 + η)) :=
      Real.exp_le_exp.mpr h_loc_3471
    _ = (weierstrass_growth_bound C n : ℝ) * exp (log (naturalRadical_1 (a * b * c) : ℝ) * (1 + η)) := by
      rw [Real.exp_add, Real.exp_log hK]

end Corollaries_1
