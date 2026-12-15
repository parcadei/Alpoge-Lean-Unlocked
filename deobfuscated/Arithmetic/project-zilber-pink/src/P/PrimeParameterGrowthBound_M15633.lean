module
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.LogSqrtBounds

theorem analytic_zero_count_bound {d c S z Q : ℝ} (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (h_mem_621 : c ^ 10 ≤ S)
    (h_ne_zero_368 : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (h_mem_158 : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) h_mem_621
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h_mem_621)
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  have h_le_3817 : 14 * c ≤ c ^ 5 := by
    have : c ^ 5 = c * c ^ 4 := by ring
    rw [this]; nlinarith
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have h_loc_8439 : 0 ≤ 7 * z := h_ne_zero_368.trans hQ
  calc d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQ h_ne_zero_368 hc0
    _ ≤ c * (7 * Real.sqrt S) := by gcongr
    _ = (14 * c) * Real.sqrt S / 2 := by ring
    _ ≤ c ^ 5 * Real.sqrt S / 2 := by gcongr
    _ ≤ Real.sqrt S * Real.sqrt S / 2 := by gcongr
    _ = S / 2 := by rw [hsq]

theorem prime_parameter_growth_bound {S G iterated_ratio_closure z lam Y Q N d c : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ iterated_ratio_closure)
    (h_loc_3728 : Real.log S ≤ iterated_ratio_closure) (h_loc_10339 : Real.log G ≤ iterated_ratio_closure) (h_loc_10063 : Real.log Y ≤ iterated_ratio_closure) (hY : 1 ≤ Y) (coordinate_height_bound_one : 1 ≤ z)
    (h_mem_158 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (homogeneous_pred : S ^ 40 ≤ lam) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (extension_size_le : c ≤ iterated_ratio_closure) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * iterated_ratio_closure ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have h_le_4437 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h_le_6280 : 0 ≤ d * Real.log Q := mul_nonneg has_matrix_derivative_at_ratio h_le_4437
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := Real.sq_sqrt (by nlinarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_le_6533 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have h_loc_8439 : 0 < z := by linarith
  have h_loc_1230 : d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQz h_le_4437 hc0.le
  have h_loc_10208 : σ ^ 2 ≤ 16 * c * z := by
    rw [hσ2]
    have : 2 ≤ 2 * c * z := by nlinarith
    nlinarith
  have h_loc_5242 : Real.log z ≤ iterated_ratio_closure / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log h_loc_8439 h_mem_158
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have h_loc_21374 : Real.log c ≤ iterated_ratio_closure := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have h_le_5807 : Real.log σ ≤ 2 * iterated_ratio_closure := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * c * z) := Real.log_le_log (by positivity) h_loc_10208
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) h_loc_8439.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_le_1756 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_le_7740 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_le_6533.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with h_arg_14139
  have h_ne_zero_861 : 0 ≤ A := by rw [h_arg_14139, hA]; linarith
  have matrix_submodule_law : A ≤ 5 * iterated_ratio_closure := by rw [h_arg_14139, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_lt_505 : 0 ≤ ρ := by positivity
  have h_loc_13210 : 2 ≤ σ * iterated_ratio_closure := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_le_6533.le
    linarith
  have h_le_1071 : ρ ≤ 202 * σ * iterated_ratio_closure := by
    have : σ * A ≤ σ * (5 * iterated_ratio_closure) := mul_le_mul_of_nonneg_left matrix_submodule_law h_le_6533.le
    rw [hρ]; linarith
  have h_le_2977 : ρ ^ 2 ≤ 652864 * c * z * iterated_ratio_closure ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * iterated_ratio_closure) ^ 2 := pow_le_pow_left₀ h_lt_505 h_le_1071 2
    have h2 : (202 * σ * iterated_ratio_closure) ^ 2 = 40804 * σ ^ 2 * iterated_ratio_closure ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * iterated_ratio_closure ^ 2 ≤ 40804 * (16 * c * z) * iterated_ratio_closure ^ 2 := by
      have := sq_nonneg iterated_ratio_closure
      gcongr
    linarith
  have h_le_5311 : Real.log (2 * Y ^ 2) ≤ 3 * iterated_ratio_closure := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  have h_le_6018 : 0 ≤ Real.log (2 * Y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_le_6593 : 0 ≤ lam := le_trans (by positivity) homogeneous_pred
  have hcc : c * c ≤ iterated_ratio_closure ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * iterated_ratio_closure ^ 5) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * c * z * iterated_ratio_closure ^ 2) := mul_le_mul_of_nonneg_left h_le_2977 h_le_6593
    have h2 : lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ lam * (652864 * c * z * iterated_ratio_closure ^ 2) * (3 * iterated_ratio_closure) :=
      mul_le_mul h1 h_le_5311 h_le_6018 (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * iterated_ratio_closure ^ 2) * (3 * iterated_ratio_closure)) =
        7834368 * (c * c) * (lam * z * iterated_ratio_closure ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * iterated_ratio_closure ^ 3) ≤ 7834368 * iterated_ratio_closure ^ 2 * (lam * z * iterated_ratio_closure ^ 3) := by
      have : 0 ≤ lam * z * iterated_ratio_closure ^ 3 := by positivity
      gcongr
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have abv_100 : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * iterated_ratio_closure ^ 2) * (3 * iterated_ratio_closure)) := by gcongr
    have h7 : 7834368 * iterated_ratio_closure ^ 2 * (lam * z * iterated_ratio_closure ^ 3) = 7834368 * (lam * z * iterated_ratio_closure ^ 5) := by ring
    linarith
  have lie_103 : 0 ≤ N := by linarith
  have h_loc_23704 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) homogeneous_pred
  have trace_nondegenerate : 32 ≤ iterated_ratio_closure ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this; linarith
  have h_mem_2075 : 32 ≤ z * iterated_ratio_closure ^ 5 := by
    have := mul_le_mul coordinate_height_bound_one trace_nondegenerate (by norm_num) h_loc_8439.le
    linarith
  have h_loc_9582 : 8 * lam ≤ lam * z * iterated_ratio_closure ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left h_mem_2075 h_le_6593
    have h2 : lam * (z * iterated_ratio_closure ^ 5) = lam * z * iterated_ratio_closure ^ 5 := by ring
    linarith
  have h_loc_17465 := mul_le_mul_of_nonneg_left hT lie_103
  have h_le_7064 := mul_le_mul_of_nonneg_left h_loc_23704 lie_103
  have h_loc_9978 := mul_le_mul_of_nonneg_left h_loc_9582 lie_103
  have root_relations : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * iterated_ratio_closure ^ 5 = 10000000 * (N * (lam * z * iterated_ratio_closure ^ 5)) := by ring
  have h_le_389 : N * (7834368 * (lam * z * iterated_ratio_closure ^ 5)) = 7834368 * (N * (lam * z * iterated_ratio_closure ^ 5)) := by ring
  have h_loc_21996 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [h_le_389] at h_loc_17465
  rw [h_loc_21996] at h_loc_9978
  have hX : 0 ≤ N * (lam * z * iterated_ratio_closure ^ 5) := by positivity
  linarith

end com_125.Field.Quantitative_1.LogSqrtBounds
