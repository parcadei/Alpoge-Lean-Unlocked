module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ExponentialMoments

theorem auxiliary_scale_bounds {T Θ : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) ∧ 4 * Θ + 1 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have h_le_3767 : 0 < Θ := by linarith
  have adj_101 : 0 < T := lt_of_lt_of_le (pow_pos h_le_3767 _) hT
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos adj_101 _
  have h_loc_23778 : s ^ 2000 = T := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have det_eq_weight_two_minor : s ^ 2 = T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_22141 : Θ ^ 3 ≤ s := by
    have h1 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) ≤ s := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le]
      norm_num
    rw [h2] at h1
    exact h1
  have h_loc_3391 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_loc_15676 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_lt_1280 : 1000000 ≤ s := by norm_num at h_loc_15676; linarith
  have h_loc_3903 : Real.log T ≤ 2000 * s := by
    rw [← h_loc_23778, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs0
    push_cast
    linarith
  have integral_base_eq : 4 * s ^ 2 ≤ T := by
    rw [← h_loc_23778]
    have h4 : s ≤ s ^ 1998 := le_self_pow₀ (by linarith) (by norm_num)
    calc 4 * s ^ 2 ≤ s ^ 1998 * s ^ 2 := by nlinarith [pow_pos hs0 2]
      _ = s ^ 2000 := by ring
  have hss : 1000000 * s ≤ s ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← det_eq_weight_two_minor]
    nlinarith
  · rw [← det_eq_weight_two_minor]
    nlinarith
  · rw [← det_eq_weight_two_minor]
    linarith

theorem exists_log_scale {T Θ b : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) (hb : b ≤ 3 * Θ) (q : ℕ) (tan_101 : 0 < q)
    (hq : Real.log q ≤ Θ) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ b ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) ∧
      Real.log Q ≤ T / 4 := by
  obtain ⟨_, h2, h3⟩ := auxiliary_scale_bounds hΘ hT
  have h_le_3767 : 0 < Θ := by linarith
  have pol_110 : 1 ≤ T := le_trans (one_le_pow₀ (by linarith)) hT
  have adj_101 : 0 < T := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast tan_101
  have h_ne_zero_1243 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ pol_110
  have h_loc_17165 : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set L := Real.log ((q : ℝ) * T ^ 10) + max b 0 with hL
  have hle_124 : 0 ≤ Real.log ((q : ℝ) * T ^ 10) := Real.log_nonneg h_loc_17165
  have hmax : 0 ≤ max b 0 := le_max_right _ _
  have h_lt_325 : 0 ≤ L := by linarith
  have h_loc_6165 : (q : ℝ) * T ^ 10 ≤ Real.exp L := by
    rw [hL, Real.exp_add, Real.exp_log (by linarith)]
    have : 1 ≤ Real.exp (max b 0) := Real.one_le_exp hmax
    nlinarith
  have h_le_5400 : 1 ≤ Real.exp L := Real.one_le_exp h_lt_325
  have hQ : Real.exp L ≤ (⌈Real.exp L⌉₊ : ℝ) := Nat.le_ceil _
  have h_loc_22335 : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos L).le
  have h_ne_zero_368 : (0 : ℝ) < ⌈Real.exp L⌉₊ := lt_of_lt_of_le (Real.exp_pos L) hQ
  have h_loc_8655 : L ≤ Real.log ⌈Real.exp L⌉₊ := by
    have := Real.log_le_log (Real.exp_pos L) hQ
    rwa [Real.log_exp] at this
  have h_le_8668 : Real.log ⌈Real.exp L⌉₊ ≤ L + 1 := by
    have h1 : (⌈Real.exp L⌉₊ : ℝ) ≤ 2 * Real.exp L := by linarith
    have h2' := Real.log_le_log h_ne_zero_368 h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp] at h2'
    have h_le_1353 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hLU : L ≤ 4 * Θ + 10 * Real.log T := by
    have e : Real.log ((q : ℝ) * T ^ 10) = Real.log q + 10 * Real.log T := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
      push_cast
      ring
    have thr_100 : max b 0 ≤ 3 * Θ := max_le hb (by linarith)
    rw [hL, e]
    linarith
  refine ⟨⌈Real.exp L⌉₊, by exact_mod_cast h_ne_zero_368, h_loc_6165.trans hQ, ?_, ?_, ?_⟩
  · linarith [le_max_left b 0]
  · linarith
  · linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ExponentialMoments
