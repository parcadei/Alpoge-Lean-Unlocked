module

public import P.SquareCornerBounds_M08298

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogExpBounds_1.PointedSubmoduleFlow

def logarithmic_scale_conditions (C₀ T h Θ Λ r M L R admissible_parameter_pair o S σ ϖ : ℝ) (K : ℕ) (Q u X Y : ℝ) : Prop :=
  (Q = Θ ^ K) ∧ (u = T ^ ((1 : ℝ) / 10)) ∧
  (X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ∧ (Y = h * T ^ 6) ∧ (1000 ≤ K) ∧
  (1 ≤ Θ) ∧ (0 < T) ∧ (1 ≤ T) ∧ (0 < r) ∧ (0 ≤ C₀) ∧ (Θ ^ 2 ≤ Q) ∧ ((10 : ℝ) ^ 6 ≤ Q) ∧ (0 < Q) ∧
  (1 ≤ Q) ∧ (100 * Θ ≤ Q) ∧ (∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T) ∧ (∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b) ∧
  (∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1)) ∧ (Q ≤ T) ∧ (T ^ 10 ≤ h) ∧ (0 < h) ∧
  (1 ≤ h) ∧ (0 < T⁻¹) ∧ (T⁻¹ ≤ 1) ∧ (0 < ϖ) ∧ (ϖ ≤ h) ∧ (T ≤ ϖ) ∧ (1 ≤ ϖ) ∧ (0 < 1 / ϖ) ∧
  (1 / ϖ ≤ T⁻¹) ∧ (ϖ * (1 / ϖ) = 1) ∧ (0 < u) ∧ (Q ^ 1000 ≤ u) ∧ (1 ≤ u) ∧ (u ≤ T) ∧ (0 < u⁻¹) ∧
  (u * u⁻¹ = 1) ∧ (u⁻¹ ≤ 1) ∧ (T⁻¹ ≤ u⁻¹) ∧ (o ≤ u⁻¹) ∧ (T ^ (-(9 / 10 : ℝ)) = u * T⁻¹) ∧
  (∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1) ∧ (1 ≤ Real.log T) ∧ (1 ≤ h * T) ∧ (Real.log T ≤ Θ) ∧
  (Real.log S = 3 * Real.log (h * T)) ∧ (0 ≤ Real.log S) ∧ (Real.log S ≤ 3 * Q) ∧ (0 ≤ M * L) ∧
  (M * L ≤ Θ ^ 2) ∧ (0 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ^ 2 = M * L) ∧
  (1 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ≤ Θ) ∧ (1 ≤ σ) ∧ (σ ≤ Q) ∧ (σ ≤ T) ∧
  (Real.log (σ / T⁻¹) = Real.log σ + Real.log T) ∧ (0 ≤ Real.log σ) ∧ (Real.log σ ≤ Real.log T) ∧
  (0 ≤ Real.log (σ / T⁻¹)) ∧ (1 + Real.log (σ / T⁻¹) ≤ Q) ∧ (1 ≤ r ^ 2) ∧ (r ≤ r ^ 2) ∧
  (0 ≤ Real.sqrt (M * L) * Real.log T) ∧ (X * ϖ ≤ admissible_parameter_pair) ∧ (R ≤ Q) ∧ (C₀ ≤ Q) ∧ (0 < admissible_parameter_pair) ∧
  (admissible_parameter_pair ≤ Q * ϖ) ∧ (admissible_parameter_pair / ϖ ≤ Q) ∧ (0 ≤ admissible_parameter_pair / ϖ) ∧ (0 ≤ Real.log (6 * admissible_parameter_pair)) ∧
  (Real.log (6 * admissible_parameter_pair) ≤ 3 * Q) ∧ (admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ ≤ 3 * Q ^ 2) ∧
  (0 ≤ admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ) ∧ (0 ≤ Real.sqrt r) ∧ (1 ≤ Real.sqrt r) ∧ (Real.sqrt r ≤ r) ∧
  (Real.sqrt (r ^ 3) = r * Real.sqrt r) ∧ (1 ≤ r * Real.sqrt r) ∧ (r * Real.sqrt r ≤ Q ^ 2) ∧
  ((r * Real.sqrt r) ^ 2 = r ^ 3) ∧ (0 < T ^ 6) ∧ (1 ≤ T ^ 6) ∧ (0 ≤ Y) ∧ (h * T ≤ Y) ∧
  (T ^ 6 ≤ Y) ∧ (h ≤ Y) ∧ (1 ≤ Y) ∧ (S = h ^ 3 * T ^ 3) ∧ (Q ^ 11 * Y ≤ S / 10 ^ 9) ∧ (T ≤ S) ∧
  (T ^ 8 ≤ S) ∧ ((10 : ℝ) ^ 9 ≤ T) ∧ (S ^ 140 ≤ Λ)

theorem configuration_map_normalization (C₀ T h Θ Λ r M L R admissible_parameter_pair o S σ ϖ : ℝ) (K : ℕ) (h_loc_6184 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (theta_pow_le_scale_1 : Θ ^ (10000 * K) ≤ T) (h_loc_2794 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_loc_16353 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_loc_20499 : M ≤ Θ) (coefficient_norm_4 : 1 ≤ L) (h_lt_858 : L ≤ Θ)
    (h_le_5079 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ admissible_parameter_pair)
    (h_loc_10765 : admissible_parameter_pair ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_le_1058 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (h_loc_6959 : σ = Real.sqrt (M * L) + 1) (h_loc_18920 : ϖ = 2 / 5 * h) :
    ∃ Q u X Y : ℝ, logarithmic_scale_conditions C₀ T h Θ Λ r M L R admissible_parameter_pair o S σ ϖ K Q u X Y := by
  have hK1 : 1000 * C₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil (1000 * C₀); rw [h_loc_6184]; push_cast; linarith
  have hK : 1000 ≤ K := by exact_mod_cast (show (1000 : ℝ) ≤ K by linarith)
  have h_le_5806 : 1 ≤ Θ := by linarith
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hr0 : 0 < r := by linarith
  have analytic_geometry : 0 ≤ C₀ := by linarith
  obtain ⟨Q, h_loc_7783⟩ : ∃ Q : ℝ, Q = Θ ^ K := ⟨_, rfl⟩
  have h_le_1350 : Θ ^ 2 ≤ Q := by rw [h_loc_7783]; exact pow_le_pow_right₀ h_le_5806 (by omega)
  have h_loc_3391 : Θ ^ 3 ≤ Q := by rw [h_loc_7783]; exact pow_le_pow_right₀ h_le_5806 (by omega)
  have h_loc_18083 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := by gcongr
  have h_le_5342 : (10 : ℝ) ^ 6 ≤ Q := by norm_num at h_loc_18083 ⊢; linarith
  have h_ne_zero_368 : 0 < Q := by linarith
  have h_loc_3705 : 1 ≤ Q := by linarith
  have h_le_6611 : 100 * Θ ≤ Q := by
    linarith [h_le_1350, mul_le_mul_of_nonneg_right hΘ (by linarith : (0 : ℝ) ≤ Θ)]
  have h_loc_21966 : Q ^ 10000 ≤ T := by rw [h_loc_7783, ← pow_mul, Nat.mul_comm]; exact theta_pow_le_scale_1
  have hQp : ∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T := fun n hn => (pow_le_pow_right₀ h_loc_3705 hn).trans h_loc_21966
  have h_mem_608 : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => pow_le_pow_right₀ h_loc_3705 hab
  have hQs : ∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1) := fun k c hc => by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (hc.trans h_le_5342) (pow_pos h_ne_zero_368 k).le]
  have h_le_2982 : Q ≤ T := by simpa using hQp 1 (by norm_num)
  have h_le_4801 : T ^ 10 ≤ h := (pow_le_pow_right₀ pol_110 (by omega)).trans h_loc_2794
  have h_le_8596 : T ≤ h := (le_self_pow₀ pol_110 (by norm_num)).trans h_le_4801
  have log_height_linear_family : 0 < h := by linarith
  have h_le_3732 : 1 ≤ h := by linarith
  have exc_101 : 0 < T⁻¹ := inv_pos.2 adj_101
  have htT : T * T⁻¹ = 1 := mul_inv_cancel₀ adj_101.ne'
  have mem_base_of_mem_dvr_localizations : T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right pol_110 exc_101.le]
  have h_ne_zero_1094 : 0 < ϖ := by rw [h_loc_18920]; linarith
  have h_le_5519 : ϖ ≤ h := by rw [h_loc_18920]; linarith
  have h_le_3822 : T ≤ ϖ := by
    rw [h_loc_18920]
    have : T ^ 2 ≤ T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hT adj_101.le]
  have h_loc_19816 : 1 ≤ ϖ := by linarith
  have h_loc_4779 : 0 < 1 / ϖ := one_div_pos.2 h_ne_zero_1094
  have hlo_148 : 1 / ϖ ≤ T⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le adj_101 h_le_3822
  have h_loc_13274 : ϖ * (1 / ϖ) = 1 := mul_one_div_cancel h_ne_zero_1094.ne'
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = T ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos adj_101 _
  have h_loc_2716 : u ^ 10 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_16678 : Q ^ 1000 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hu0.le ?_
    rw [h_loc_2716, ← pow_mul]; exact hQp _ (by norm_num)
  have hu1 : 1 ≤ u := (one_le_pow₀ h_loc_3705).trans h_loc_16678
  have h_loc_1774 : u ≤ T := by rw [← h_loc_2716]; exact le_self_pow₀ hu1 (by norm_num)
  have h_lt_697 : 0 < u⁻¹ := inv_pos.2 hu0
  have h_ne_zero_489 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have h_le_8820 : u⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hu1 h_lt_697.le]
  have htu : T⁻¹ ≤ u⁻¹ := by
    have := one_div_le_one_div_of_le hu0 h_loc_1774; rwa [one_div, one_div] at this
  have polynomial_bound_of_arithmetic_point : o ≤ u⁻¹ := by
    refine h_le_1058.trans ?_
    rw [hud, ← Real.rpow_neg adj_101.le]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_10575 : T ^ (-(9 / 10 : ℝ)) = u * T⁻¹ := by
    rw [hud, ← Real.rpow_neg_one, ← Real.rpow_add adj_101]; congr 1; norm_num
  have h_loc_6133 : ∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1 := fun n hn => by
    rw [← h_ne_zero_489]; exact mul_le_mul_of_nonneg_right ((h_mem_608 n 1000 hn).trans h_loc_16678) h_lt_697.le
  have h_le_6777 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have h_loc_7722 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_loc_4601 : Real.log T ≤ Θ := (Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h_le_3732)).trans h_loc_16353
  have hlh : Real.log h ≤ Θ := (Real.log_le_log log_height_linear_family (le_mul_of_one_le_right log_height_linear_family.le pol_110)).trans h_loc_16353
  have h_mem_1551 : Real.log S = 3 * Real.log (h * T) := by rw [hSd, Real.log_pow]; norm_num
  have h_le_4130 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_loc_7722
  have h_le_6483 : 0 ≤ Real.log S := by rw [h_mem_1551]; linarith
  have h_le_736 : Real.log S ≤ 3 * Q := by rw [h_mem_1551]; linarith
  have h_le_3894 : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have scalar_field_condition : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le (by linarith) coefficient_norm_4
  have h_le_3636 : M * L ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul h_loc_20499 h_lt_858 (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (M * L) := Real.sqrt_nonneg _
  have det_eq_weight_two_minor : Real.sqrt (M * L) ^ 2 = M * L := Real.sq_sqrt h_le_3894
  have hs1 : 1 ≤ Real.sqrt (M * L) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt scalar_field_condition
  have h_loc_25162 : Real.sqrt (M * L) ≤ Θ := (Real.sqrt_le_sqrt h_le_3636).trans_eq (Real.sqrt_sq (by linarith))
  have hσ1 : 1 ≤ σ := by rw [h_loc_6959]; linarith
  have h_loc_22762 : σ ≤ Q := by rw [h_loc_6959]; linarith
  have h_loc_23734 : σ ≤ T := by linarith
  have homogeneous_pred : Real.log (σ / T⁻¹) = Real.log σ + Real.log T := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith : (0 : ℝ) < σ).ne' adj_101.ne']
  have h_le_1332 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_le_5848 : Real.log σ ≤ Real.log T := Real.log_le_log (by linarith) h_loc_23734
  have h_le_6593 : 0 ≤ Real.log (σ / T⁻¹) := by rw [homogeneous_pred]; linarith
  have h_le_8384 : 1 + Real.log (σ / T⁻¹) ≤ Q := by rw [homogeneous_pred]; linarith
  have rea_104 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have h_le_4321 : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have h_le_4278 : 0 ≤ Real.sqrt (M * L) * Real.log T := mul_nonneg hs0 (by linarith)
  obtain ⟨X, h_mem_1673⟩ : ∃ X : ℝ, X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) :=
    ⟨_, rfl⟩
  rw [← h_mem_1673] at h_le_5079
  obtain ⟨E, h_le_3797⟩ : ∃ E : ℝ, E = Θ ^ (1000 * C₀) := ⟨_, rfl⟩
  rw [← h_le_3797] at h_loc_10765
  have h_le_784 : E ≤ Q := by
    rw [h_le_3797, h_loc_7783, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_le_5806 hK1
  have h_le_4910 : X * ϖ ≤ admissible_parameter_pair := by rw [h_loc_18920]; exact h_le_5079
  have h_le_2942 : admissible_parameter_pair ≤ ϖ * E := by rw [h_loc_18920]; exact h_loc_10765
  have hXE : X ≤ E := by
    by_contra hc; push_neg at hc; have := mul_lt_mul_of_pos_right hc h_ne_zero_1094; linarith
  have hA : 1000 ≤ 1000 * C₀ * r ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC₀ rea_104; linarith
  have hXR : 1000 * R ≤ X := by
    rw [h_mem_1673]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2 - 1000) (by linarith : (0 : ℝ) ≤ R),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_le_4278]
  have hXC : 1000 * C₀ ≤ X := by
    rw [h_mem_1673]
    have h1 : 1 ≤ r ^ 2 * R := one_le_mul_of_one_le_of_one_le rea_104 hR
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1000 * C₀),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_le_4278]
  have matrix_submodule_condition_23 : R ≤ Q := by linarith
  have h_le_5854 : C₀ ≤ Q := by linarith
  have h_le_8412 : 1000 * ϖ ≤ X * ϖ := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1094.le
  have h_loc_16196 : 0 < admissible_parameter_pair := by linarith
  have h_le_797 : admissible_parameter_pair ≤ Q * ϖ := by linarith [mul_le_mul_of_nonneg_left h_le_784 h_ne_zero_1094.le]
  have h_le_3074 : admissible_parameter_pair / ϖ ≤ Q := (div_le_iff₀ h_ne_zero_1094).2 h_le_797
  have h_le_1387 : 0 ≤ admissible_parameter_pair / ϖ := div_nonneg h_loc_16196.le h_ne_zero_1094.le
  have h_le_8160 : 0 ≤ Real.log (6 * admissible_parameter_pair) := Real.log_nonneg (by linarith)
  have h_le_4319 : Real.log (6 * admissible_parameter_pair) ≤ 3 * Q := by
    have h1 : 6 * admissible_parameter_pair ≤ h * Q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h_le_5519 h_ne_zero_368.le,
        mul_nonneg (mul_nonneg log_height_linear_family.le h_ne_zero_368.le) (by linarith : (0 : ℝ) ≤ Q - 6)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul log_height_linear_family.ne' (pow_pos h_ne_zero_368 2).ne', Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos h_ne_zero_368
    push_cast at h2
    linarith
  have h_le_3326 : admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ ≤ 3 * Q ^ 2 := by
    have a1 : admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ = admissible_parameter_pair / ϖ * Real.log (6 * admissible_parameter_pair) := by ring
    have a2 : admissible_parameter_pair / ϖ * Real.log (6 * admissible_parameter_pair) ≤ Q * (3 * Q) := mul_le_mul h_le_3074 h_le_4319 h_le_8160 h_ne_zero_368.le
    linarith
  have h_le_1627 : 0 ≤ admissible_parameter_pair * Real.log (6 * admissible_parameter_pair) / ϖ := div_nonneg (mul_nonneg h_loc_16196.le h_le_8160) h_ne_zero_1094.le
  have h_lt_1339 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have h_le_1581 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have h_le_6473 : 1 ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have h_le_4031 : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt h_le_4321).trans_eq (Real.sqrt_sq hr0.le)
  have hlo_128 : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
    rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have h_le_4741 : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr h_le_6473
  have h_le_1922 : r * Real.sqrt r ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) h_lt_1339 h_ne_zero_368.le
  have h_loc_14173 : (r * Real.sqrt r) ^ 2 = r ^ 3 := by rw [mul_pow, h_le_1581]; ring
  obtain ⟨Y, h_le_8416⟩ : ∃ Y : ℝ, Y = h * T ^ 6 := ⟨_, rfl⟩
  have matrix_submodule_eq : 0 < T ^ 6 := pow_pos adj_101 6
  have h_le_798 : 1 ≤ T ^ 6 := one_le_pow₀ pol_110
  have h_mem_1528 : 0 ≤ Y := by rw [h_le_8416]; exact (mul_pos log_height_linear_family matrix_submodule_eq).le
  have h_le_7495 : h * T ≤ Y := by
    rw [h_le_8416]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ pol_110 (by norm_num)) log_height_linear_family.le
  have h_le_8285 : T ^ 6 ≤ Y := by rw [h_le_8416]; exact le_mul_of_one_le_left matrix_submodule_eq.le h_le_3732
  have h_le_5879 : h ≤ Y := by rw [h_le_8416]; exact le_mul_of_one_le_right log_height_linear_family.le h_le_798
  have h_le_6454 : 1 ≤ Y := by linarith
  have hS : S = h ^ 3 * T ^ 3 := by rw [hSd, mul_pow]
  have contains_special_linear_2 : Q ^ 11 * Y ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), hS, h_le_8416]
    have e0 : (10 : ℝ) ^ 9 ≤ Q ^ 2 := by linarith [mul_le_mul h_le_5342 h_le_5342 (by norm_num) h_ne_zero_368.le]
    have e1 : Q ^ 11 * 10 ^ 9 ≤ T :=
      calc Q ^ 11 * 10 ^ 9 ≤ Q ^ 11 * Q ^ 2 := mul_le_mul_of_nonneg_left e0 (pow_pos h_ne_zero_368 11).le
        _ = Q ^ 13 := by ring
        _ ≤ T := hQp 13 (by norm_num)
    have e2 : T ^ 4 ≤ h ^ 2 :=
      ((pow_le_pow_right₀ pol_110 (by norm_num : 4 ≤ 10)).trans h_le_4801).trans
        (le_self_pow₀ h_le_3732 (by norm_num))
    calc Q ^ 11 * (h * T ^ 6) * 10 ^ 9 = (Q ^ 11 * 10 ^ 9) * (h * T ^ 6) := by ring
      _ ≤ T * (h * T ^ 6) := mul_le_mul_of_nonneg_right e1 (mul_pos log_height_linear_family matrix_submodule_eq).le
      _ = h * T ^ 3 * T ^ 4 := by ring
      _ ≤ h * T ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left e2 (mul_pos log_height_linear_family (pow_pos adj_101 3)).le
      _ = h ^ 3 * T ^ 3 := by ring
  have hTS : T ≤ S := by
    rw [hS]
    have combined_bound_eq : T ≤ T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) h_le_3732) (pow_pos adj_101 3).le]
  have h_le_2992 : T ^ 8 ≤ S := by
    rw [hS]
    calc T ^ 8 ≤ T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
      _ ≤ h := h_le_4801
      _ ≤ h ^ 3 := le_self_pow₀ h_le_3732 (by norm_num)
      _ ≤ h ^ 3 * T ^ 3 := le_mul_of_one_le_right (pow_pos log_height_linear_family 3).le (one_le_pow₀ pol_110)
  have h_le_889 : (10 : ℝ) ^ 9 ≤ T := by
    have := hQp 2 (by norm_num); linarith [mul_le_mul h_le_5342 h_le_5342 (by norm_num) h_ne_zero_368.le]
  have h_le_2915 : S ^ 140 ≤ Λ := by
    rw [hSd, ← pow_mul]; exact (pow_le_pow_right₀ h_loc_7722 (by omega)).trans hΛ
  refine ⟨Q, u, X, Y, ?_⟩
  unfold logarithmic_scale_conditions
  exact ⟨h_loc_7783, hud, h_mem_1673, h_le_8416, hK, h_le_5806, adj_101, pol_110, hr0, analytic_geometry, h_le_1350, h_le_5342, h_ne_zero_368, h_loc_3705, h_le_6611, hQp,
    h_mem_608, hQs, h_le_2982, h_le_4801, log_height_linear_family, h_le_3732, exc_101, mem_base_of_mem_dvr_localizations, h_ne_zero_1094, h_le_5519, h_le_3822, h_loc_19816, h_loc_4779, hlo_148, h_loc_13274,
    hu0, h_loc_16678, hu1, h_loc_1774, h_lt_697, h_ne_zero_489, h_le_8820, htu, polynomial_bound_of_arithmetic_point, h_loc_10575, h_loc_6133, h_le_6777, h_loc_7722, h_loc_4601, h_mem_1551,
    h_le_6483, h_le_736, h_le_3894, h_le_3636, hs0, det_eq_weight_two_minor, hs1, h_loc_25162, hσ1, h_loc_22762, h_loc_23734, homogeneous_pred, h_le_1332, h_le_5848, h_le_6593,
    h_le_8384, rea_104, h_le_4321, h_le_4278, h_le_4910, matrix_submodule_condition_23, h_le_5854, h_loc_16196, h_le_797, h_le_3074, h_le_1387, h_le_8160, h_le_4319, h_le_3326,
    h_le_1627, h_lt_1339, h_le_6473, h_le_4031, hlo_128, h_le_4741, h_le_1922, h_loc_14173, matrix_submodule_eq, h_le_798, h_mem_1528, h_le_7495, h_le_8285, h_le_5879,
    h_le_6454, hS, contains_special_linear_2, hTS, h_le_2992, h_le_889, h_le_2915⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogExpBounds_1.PointedSubmoduleFlow
