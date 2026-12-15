module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5

theorem seven_le_exp {E : ℝ} (hE : 2 ≤ E) : 7 ≤ Real.exp E := by
  have h1 := Real.sum_le_exp_of_nonneg (x := 2) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h3 : Real.exp 2 ≤ Real.exp E := Real.exp_le_exp.mpr hE
  linarith

theorem exp_scale_parameter_bound {G E extension_set_of_finset R' subgroup_coefficient_ring card_common_zeros_le_of_not_dvd : ℝ} {K : ℕ} (hG : Real.exp E = G) (hE : 2 ≤ E) (finite_group_eq : 1 ≤ card_common_zeros_le_of_not_dvd)
    (extension_size_le : 1 ≤ extension_set_of_finset) (h_le_8234 : extension_set_of_finset ≤ G) (hR' : 1 ≤ R') (h_le_732 : R' ≤ G ^ 2) (hB : 0 ≤ subgroup_coefficient_ring) (h_lt_646 : subgroup_coefficient_ring ≤ G) :
    card_common_zeros_le_of_not_dvd * extension_set_of_finset ^ 2 * R' * (subgroup_coefficient_ring + 1 + Real.log (2 * R' * (1 + 2 * K * (4 * G ^ 7)) /
      (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹)) ^ 2 ≤ 10 ^ 4 * card_common_zeros_le_of_not_dvd * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
  have polynomial_matrix_identity_2 : 7 ≤ G := hG ▸ seven_le_exp hE
  have hne_106 : 0 < G := by linarith
  have h_lt_1275 : E ≤ G := by have := Real.add_one_le_exp E; linarith
  have h_le_7296 : Real.log G = E := by rw [← hG, Real.log_exp]
  have h_ne_zero_472 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith
  have hℓ : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  have h_lt_925 : 0 < G ^ 7 := pow_pos hne_106 7
  have hmid : 0 ≤ 2 * (K : ℝ) * (4 * G ^ 7) := by positivity
  have hX : 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) / (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ =
      2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) := div_inv_eq_mul _ _
  rw [hX]
  have hX1 : 1 ≤ 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ (by linarith)))
  have h_le_8419 : 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) ≤
      16 * ((K : ℝ) + 1) ^ 9 * G ^ 89 := by
    have h1 : 1 + 2 * (K : ℝ) * (4 * G ^ 7) ≤ 8 * G ^ 7 * ((K : ℝ) + 1) := by
      have : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    calc 2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80)
        ≤ 2 * G ^ 2 * (8 * G ^ 7 * ((K : ℝ) + 1)) * (((K : ℝ) + 1) ^ 8 * G ^ 80) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h1 (by linarith) (by positivity))
            (by positivity)
      _ = 16 * ((K : ℝ) + 1) ^ 9 * G ^ 89 := by ring
  have h_le_3053 : Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) * (((K : ℝ) + 1) ^ 8 * G ^ 80)) ≤
      15 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
    calc _ ≤ Real.log (16 * ((K : ℝ) + 1) ^ 9 * G ^ 89) := Real.log_le_log (by linarith) h_le_8419
      _ = Real.log 16 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_pow, h_le_7296]
        push_cast; ring
      _ ≤ 15 + 9 * Real.log ((K : ℝ) + 1) + 89 * E := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num); linarith
  have hle_124 := Real.log_nonneg hX1
  have hB0 : 0 ≤ subgroup_coefficient_ring + 1 + Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) *
      (((K : ℝ) + 1) ^ 8 * G ^ 80)) := by linarith
  have h_loc_22652 : subgroup_coefficient_ring + 1 + Real.log (2 * R' * (1 + 2 * (K : ℝ) * (4 * G ^ 7)) *
      (((K : ℝ) + 1) ^ 8 * G ^ 80)) ≤ 93 * G * (1 + Real.log ((K : ℝ) + 1)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ G - 1) hℓ]
  have hc : card_common_zeros_le_of_not_dvd * extension_set_of_finset ^ 2 * R' ≤ card_common_zeros_le_of_not_dvd * G ^ 4 := by
    have h1 : extension_set_of_finset ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) h_le_8234 2
    have h2 : extension_set_of_finset ^ 2 * R' ≤ G ^ 2 * G ^ 2 := mul_le_mul h1 h_le_732 (by linarith) (by positivity)
    calc card_common_zeros_le_of_not_dvd * extension_set_of_finset ^ 2 * R' = card_common_zeros_le_of_not_dvd * (extension_set_of_finset ^ 2 * R') := by ring
      _ ≤ card_common_zeros_le_of_not_dvd * (G ^ 2 * G ^ 2) := mul_le_mul_of_nonneg_left          h2 (by linarith)
      _ = card_common_zeros_le_of_not_dvd * G ^ 4 := by ring
  have hsq := pow_le_pow_left₀ hB0 h_loc_22652 2
  have analytic_geometry : 0 ≤ card_common_zeros_le_of_not_dvd * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  calc _ ≤ card_common_zeros_le_of_not_dvd * G ^ 4 * (93 * G * (1 + Real.log ((K : ℝ) + 1))) ^ 2 :=
        mul_le_mul hc hsq (sq_nonneg _) (mul_nonneg (by linarith) (by positivity))
    _ = 8649 * (card_common_zeros_le_of_not_dvd * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by ring
    _ ≤ 10 ^ 4 * (card_common_zeros_le_of_not_dvd * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) analytic_geometry
    _ = _ := by ring

theorem normalized_scale_ratio_bounds {G card_common_zeros_le_of_not_dvd H : ℝ} {K : ℕ} (hG : 7 ≤ G) (finite_group_eq : 1 ≤ card_common_zeros_le_of_not_dvd)
    (hH : H = 10 ^ 4 * card_common_zeros_le_of_not_dvd * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :
    0 ≤ 4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ∧
      4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ≤
        10 ^ 30 * card_common_zeros_le_of_not_dvd * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
  have hne_106 : 0 < G := by linarith
  have analytic_geometry : 0 < card_common_zeros_le_of_not_dvd := by linarith
  have hK1 : (1 : ℝ) ≤ K + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hℓ : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  have hL : 4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4 =
      32 * 10 ^ 24 * G ^ 62 * (H + 1) := by
    rw [inv_pow, div_inv_eq_mul]; ring
  have pol_110 : 1 ≤ 10 ^ 4 * card_common_zeros_le_of_not_dvd * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) finite_group_eq) (one_le_pow₀ (by linarith)))
      (one_le_pow₀ (by linarith))
  have h_ne_zero_173 : 0 ≤ H := by rw [hH]; linarith
  have hle_101 : H + 1 ≤ 2 * (10 ^ 4 * card_common_zeros_le_of_not_dvd * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by
    rw [hH]; linarith
  rw [hL]
  refine ⟨by positivity, ?_⟩
  calc 32 * 10 ^ 24 * G ^ 62 * (H + 1)
      ≤ 32 * 10 ^ 24 * G ^ 62 * (2 * (10 ^ 4 * card_common_zeros_le_of_not_dvd * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle_101 (by positivity)
    _ = 64 * 10 ^ 28 * (card_common_zeros_le_of_not_dvd * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) := by ring
    _ ≤ 10 ^ 30 * (card_common_zeros_le_of_not_dvd * G ^ 69 * (1 + Real.log ((K : ℝ) + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem scaled_error_bounds {G A h_le_8259 δ κ : ℝ} {K : ℕ} (hG : 7 ≤ G) (hA : 1 ≤ A) (h_subset_71 : A ≤ G)
    (hδ1 : h_le_8259 = (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹) (hδ : 0 ≤ δ) (h_loc_4262 : δ ≤ h_le_8259)
    (hκ : κ = A * δ * (4 * G ^ 7)) :
    0 ≤ κ ∧ κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ ∧ (10 ^ 6 * G ^ 13)⁻¹ ^ 4 + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4 ∧
      h_le_8259 ≤ G⁻¹ ∧ h_le_8259 ≤ 1 ∧ 0 < h_le_8259 := by
  have hne_106 : 0 < G := by linarith
  have hK1 : (1 : ℝ) ≤ K + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hK0 : (0 : ℝ) < K + 1 := by linarith
  have hP : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 8 := one_le_pow₀ hK1
  have h_lt_1318 : 0 < G ^ 80 := pow_pos hne_106 80
  have h_lt_613 : 0 < h_le_8259 := by rw [hδ1]; positivity
  have h_le_3036 : h_le_8259 ≤ (G ^ 80)⁻¹ := by
    rw [hδ1]; exact inv_anti₀ h_lt_1318 (le_mul_of_one_le_left h_lt_1318.le hP)
  have h_le_2960 : G ≤ G ^ 80 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_3552 : h_le_8259 ≤ G⁻¹ := h_le_3036.trans (inv_anti₀ hne_106 h_le_2960)
  have h_le_8052 : h_le_8259 ≤ 1 := h_le_3552.trans (inv_le_one_of_one_le₀ (by linarith))
  have h_loc_8506 : 0 ≤ κ := by rw [hκ]; exact mul_nonneg (mul_nonneg (by linarith) hδ) (by positivity)
  have h_le_1469 : κ ≤ 4 * G ^ 8 * h_le_8259 := by
    rw [hκ]
    calc A * δ * (4 * G ^ 7) ≤ G * h_le_8259 * (4 * G ^ 7) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_subset_71 h_loc_4262 hδ hne_106.le) (by positivity)
      _ = 4 * G ^ 8 * h_le_8259 := by ring
  have h_loc_9582 : G ^ 8 * (G ^ 8)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h_loc_14902 : 4 * G ^ 8 * (G ^ 80)⁻¹ = 4 * (G ^ 72)⁻¹ := by
    calc 4 * G ^ 8 * (G ^ 80)⁻¹ = 4 * (G ^ 8 * (G ^ 8)⁻¹) * (G ^ 72)⁻¹ := by
          rw [show G ^ 80 = G ^ 8 * G ^ 72 by ring, mul_inv]; ring
      _ = 4 * (G ^ 72)⁻¹ := by rw [h_loc_9582]; ring
  have h_loc_15238 : (4 : ℝ) ≤ G ^ 72 :=
    (by linarith : (4 : ℝ) ≤ G).trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_le_268 : 4 * (G ^ 72)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_loc_15238
  have h_loc_21640 : κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ := by
    calc κ ≤ 4 * G ^ 8 * h_le_8259 := h_le_1469
      _ = (((K : ℝ) + 1) ^ 8)⁻¹ * (4 * G ^ 8 * (G ^ 80)⁻¹) := by rw [hδ1, mul_inv]; ring
      _ = (((K : ℝ) + 1) ^ 8)⁻¹ * (4 * (G ^ 72)⁻¹) := by rw [h_loc_14902]
      _ ≤ (((K : ℝ) + 1) ^ 8)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_le_268 (by positivity)
      _ = _ := mul_one _
  have h_loc_23369 : 2 * κ ≤ 8 * (G ^ 72)⁻¹ := by
    have h4 : 4 * G ^ 8 * h_le_8259 ≤ 4 * G ^ 8 * (G ^ 80)⁻¹ :=
      mul_le_mul_of_nonneg_left h_le_3036 (by positivity)
    rw [h_loc_14902] at h4; linarith
  have ha : (10 ^ 6 * G ^ 13)⁻¹ ^ 4 = (10 ^ 24 * G ^ 52)⁻¹ := by rw [inv_pow]; congr 1; ring
  have hb : ((200 * G ^ 9)⁻¹) ^ 4 = (1600000000 : ℝ)⁻¹ * (G ^ 36)⁻¹ := by
    rw [inv_pow, ← mul_inv]; congr 1; ring
  have hu : (G ^ 72)⁻¹ ≤ ((7 : ℝ) ^ 36)⁻¹ * (G ^ 36)⁻¹ := by
    rw [show G ^ 72 = G ^ 36 * G ^ 36 by ring, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hG 36))
      (by positivity)
  have hA' : (10 ^ 24 * G ^ 52)⁻¹ ≤ (10 ^ 24 : ℝ)⁻¹ * (G ^ 36)⁻¹ := by
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) (by positivity)
  have hu0 : 0 ≤ (G ^ 36)⁻¹ := by positivity
  have hnum : (10 ^ 24 : ℝ)⁻¹ + 8 * ((7 : ℝ) ^ 36)⁻¹ ≤ (1600000000 : ℝ)⁻¹ := by norm_num
  have height_bound_prod := mul_le_mul_of_nonneg_right hnum hu0
  refine ⟨h_loc_8506, h_loc_21640, ?_, h_le_3552, h_le_8052, h_lt_613⟩
  rw [ha, hb]
  nlinarith

theorem linear_count_le_log_cube {G : ℝ} (hG : 7 ≤ G) :
    (10 ^ 6 * G ^ 13)⁻¹ ^ 4 ≤ ((100 * G ^ 3)⁻¹ / (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7))) ^ 4 := by
  have hne_106 : 0 < G := by linarith
  have h : (10 ^ 6 * G ^ 13)⁻¹ ≤ (100 * G ^ 3)⁻¹ / (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7)) := by
    rw [div_eq_mul_inv, ← mul_inv,
      show 100 * G ^ 3 * (40 * (4 * G) * (2 * G ^ 2) * (4 * G ^ 7)) = 128000 * G ^ 13 by ring]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact pow_le_pow_left₀ (by positivity) h 4

theorem fourth_root_error_le_one {X κ : ℝ} {K : ℕ} (hX : 0 ≤ X) (hκ : 0 ≤ κ) (h_mem_1116 : κ ≤ (((K : ℝ) + 1) ^ 8)⁻¹)
    (hK : 152 * X ^ (152 : ℝ) ≤ K) : 152 * X ^ (152 : ℝ) * (((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 := by
  have h_ne_zero_472 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hK0 : (0 : ℝ) < K + 1 := by linarith
  have hk : κ ^ (1 / 4 : ℝ) ≤ (((K : ℝ) + 1) ^ 2)⁻¹ := by
    have he : (((K : ℝ) + 1) ^ 8)⁻¹ = ((((K : ℝ) + 1) ^ 2)⁻¹) ^ ((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, inv_pow, ← pow_mul]
    calc κ ^ (1 / 4 : ℝ) ≤ ((((K : ℝ) + 1) ^ 8)⁻¹) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hκ h_mem_1116 (by norm_num)
      _ = (((K : ℝ) + 1) ^ 2)⁻¹ := by
          rw [he, ← Real.rpow_mul (by positivity)]; norm_num
  have hY : 0 ≤ 152 * X ^ (152 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hX _)
  have hR : 0 ≤ ((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ) := mul_nonneg hK0.le (Real.rpow_nonneg hκ _)
  calc 152 * X ^ (152 : ℝ) * (((K : ℝ) + 1) * κ ^ (1 / 4 : ℝ))
      ≤ (K : ℝ) * (((K : ℝ) + 1) * (((K : ℝ) + 1) ^ 2)⁻¹) :=
        mul_le_mul hK (mul_le_mul_of_nonneg_left hk hK0.le) hR h_ne_zero_472
    _ = (K : ℝ) / ((K : ℝ) + 1) := by field_simp
    _ ≤ 1 := by rw [div_le_one hK0]; linarith

theorem exponential_scale_bound {G E card_common_zeros_le_of_not_dvd c c₀ L : ℝ} {K : ℕ} (hG : Real.exp E = G) (hE : 2 ≤ E) (finite_group_eq : 1 ≤ card_common_zeros_le_of_not_dvd)
    (hc : 1 ≤ c) (hcc : c ≤ c₀) (hL : L ≤ 2 * K * (4 * G ^ 7))
    (hK : 10 ^ 30 * card_common_zeros_le_of_not_dvd * G ^ 69 * ((K : ℝ) + 1) ≤ Real.exp (E ^ c * c)) :
    L ≤ Real.exp (E ^ c₀ * c₀) := by
  have polynomial_matrix_identity_2 : 7 ≤ G := hG ▸ seven_le_exp hE
  have hne_106 : 0 < G := by linarith
  have h_ne_zero_472 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_le_533 : G ^ 7 ≤ G ^ 69 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (K : ℝ) * G ^ 7 ≤ ((K : ℝ) + 1) * G ^ 69 :=
    mul_le_mul (by linarith) h_le_533 (by positivity) (by linarith)
  have h3 : 0 ≤ ((K : ℝ) + 1) * G ^ 69 := by positivity
  have h4 := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 10 ^ 30 * card_common_zeros_le_of_not_dvd by nlinarith) h3
  have h5 : 2 * (K : ℝ) * (4 * G ^ 7) ≤ 10 ^ 30 * card_common_zeros_le_of_not_dvd * G ^ 69 * ((K : ℝ) + 1) := by nlinarith
  have abv_100 : E ^ c * c ≤ E ^ c₀ * c₀ :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hcc) hcc (by linarith)
      (Real.rpow_nonneg (by linarith) _)
  exact hL.trans (h5.trans (hK.trans (Real.exp_le_exp.mpr abv_100)))

end ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5
