module

public import P.GaloisInfinitePlace_M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_log_scale_constraints (a : ℝ) (ha : 0 ≤ a) (cH d K₀ : ℕ) (hd : 1 ≤ d) (h_arg_13372 B : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (lo Y extension_set_of_finset q : ℝ) (q₀ : ℕ), 1 ≤ lo → lo ≤ Y → Real.log Y ≤ B * Real.log x → extension_set_of_finset ^ 10 ≤ Real.log x →
      x ^ 2 ≤ Real.log q → 0 < q → x ^ log_scale_constant a cH ≤ q₀ → (q₀ : ℝ) ≤ 2 * x ^ log_scale_constant a cH →
      exponential_estimate_1 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) ∧ 100 ≤ exponential_estimate_1 d q₀ x a ∧
      x ≤ exponential_estimate_1 d q₀ x a ∧ extension_set_of_finset ^ 10 ≤ exponential_estimate_1 d q₀ x a ∧ Real.log lo ≤ Real.sqrt (exponential_estimate_1 d q₀ x a) ∧
      Real.log Y ≤ Real.sqrt (exponential_estimate_1 d q₀ x a) ∧ 10 * |h_arg_13372| * max extension_set_of_finset 1 ≤ exponential_estimate_1 d q₀ x a ∧ (K₀ : ℝ) < q₀ ∧
      x ≤ q₀ ∧ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ exponential_estimate_1 d q₀ x a ∧ ((q₀ : ℝ) ^ 2) ^ d ≤ exponential_estimate_1 d q₀ x a ∧
      (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ exponential_estimate_1 d q₀ x a ∧ Real.log ((q₀ : ℝ) ^ 2) ≤ exponential_estimate_1 d q₀ x a ∧
      (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
  set C := log_scale_constant a cH with h_loc_13171
  have h_le_8590 : 80 ≤ C := by
    have h0 : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    simp only [h_loc_13171, log_scale_constant]
    linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hB0 := abs_nonneg B
  have hc0 := abs_nonneg h_arg_13372
  set T : ℝ := 4 * |B| + 50 * |h_arg_13372| + 4 * C + K₀ + 10 with hT
  refine ⟨T ^ 4, fun x hx lo Y extension_set_of_finset q q₀ hlo h_le_6472 hY extension_size_le rat_norm_inv_two_le_one hq h_arg_10402 h_arg_1884 => ?_⟩
  have h_ne_zero_1243 : 10 ≤ T := by linarith
  have h_loc_10516 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_8028 : T ≤ x := le_trans h_loc_10516 hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_loc_18083 : (100 : ℝ) ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h_ne_zero_1243 4
    norm_num at h
    linarith
  set t : ℝ := x ^ ((1 : ℝ) / 4) with ht
  have exc_101 : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have analytic_estimate_of_local_bounds : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have h_loc_10696 : T ≤ t := by
    have h4 : T ^ 4 ≤ t ^ 4 := by rw [analytic_estimate_of_local_bounds]; exact hx
    exact le_of_pow_le_pow_left₀ (by norm_num) exc_101 h4
  have h_loc_3078 : 10 ≤ t := le_trans h_ne_zero_1243 h_loc_10696
  have h_loc_23286 : Real.log x ≤ 4 * t := by
    rw [← analytic_estimate_of_local_bounds, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    push_cast
    linarith
  have h_lt_1079 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_2328 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have h_loc_22164 : Real.sqrt x = t ^ 2 := by
    rw [← analytic_estimate_of_local_bounds, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hxC : x ≤ x ^ C := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ C := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : x ≤ (q₀ : ℝ) := le_trans hxC h_arg_10402
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₀ := by linarith
  have h_loc_20234 : (2 : ℝ) ≤ q₀ := by linarith
  have h_lt_1326 : (0 : ℝ) < q₀ := by linarith
  have h_le_530 : 0 ≤ x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hxa : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_loc_8140 : x ≤ x ^ (4 * (a + 30)) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_loc_16332 : (1 : ℝ) ≤ (q₀ : ℝ) ^ (10 * d) := one_le_pow₀ tangent_size_one_of_height_axioms
  have int_109 : exponential_estimate_1 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
  have h_loc_21712 : x ≤ exponential_estimate_1 d q₀ x a :=
    le_trans h_loc_8140 (by rw [int_109]; exact le_mul_of_one_le_left h_le_530 h_loc_16332)
  have h_loc_19606 : (q₀ : ℝ) ^ (10 * d) ≤ exponential_estimate_1 d q₀ x a := by
    rw [int_109]; exact le_mul_of_one_le_right (by positivity) hxa
  have h_ne_zero_1119 : t ^ 2 ≤ Real.sqrt (exponential_estimate_1 d q₀ x a) := by
    rw [← h_loc_22164]; exact Real.sqrt_le_sqrt h_loc_21712
  have hBt : 4 * |B| ≤ t := by linarith
  have h_loc_10315 : B * Real.log x ≤ t ^ 2 := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_lt_1079
    have h2 : |B| * Real.log x ≤ |B| * (4 * t) := mul_le_mul_of_nonneg_left h_loc_23286 hB0
    have h3 : 4 * |B| * t ≤ t * t := mul_le_mul_of_nonneg_right hBt exc_101
    linarith
  have h_le_6598 : Real.log lo ≤ Real.log Y := Real.log_le_log (by linarith) h_le_6472
  have hle_130 : 0 ≤ Real.log lo := Real.log_nonneg hlo
  have hE : exponential_estimate_1 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := by
    have h_loc_9528 : (q₀ : ℝ) ^ (10 * d) ≤ (2 * x ^ C) ^ (10 * d) := pow_le_pow_left₀ h_lt_1326.le h_arg_1884 _
    have h_le_8449 : (2 * x ^ C) ^ (10 * d) ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_mul hx0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_nonneg (Real.rpow_nonneg hx0.le C) _)
    have hsum : x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30))
        = x ^ (((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)
        ≤ 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 ≤ (d : ℝ) * ((a + 12) * cH) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have h2 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg (by linarith) ha
      simp only [h_loc_13171, log_scale_constant]
      push_cast
      linarith
    calc exponential_estimate_1 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
      _ ≤ (2 * x ^ C) ^ (10 * d) * x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right h_loc_9528 h_le_530
      _ ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right h_le_8449 h_le_530
      _ = _ := hsum
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_le_3644 : 10 * |h_arg_13372| * max extension_set_of_finset 1 ≤ exponential_estimate_1 d q₀ x a := by
    have hm : max extension_set_of_finset 1 ≤ 1 + 4 * t := by
      rcases le_or_gt extension_set_of_finset 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le]
        have : extension_set_of_finset ≤ extension_set_of_finset ^ 10 := by
          calc extension_set_of_finset = extension_set_of_finset ^ 1 := (pow_one _).symm
            _ ≤ extension_set_of_finset ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        linarith
    have hct : 50 * |h_arg_13372| ≤ t := by linarith
    have h1 : 10 * |h_arg_13372| * max extension_set_of_finset 1 ≤ 10 * |h_arg_13372| * (1 + 4 * t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : |h_arg_13372| * 1 ≤ |h_arg_13372| * t := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h3 : 50 * |h_arg_13372| * t ≤ t * t := mul_le_mul_of_nonneg_right hct exc_101
    have h4 : t * t ≤ x := by
      rw [← analytic_estimate_of_local_bounds]
      have h5 : (1 : ℝ) ≤ t * t := by nlinarith only [h_loc_3078]
      have abv_100 := mul_le_mul_of_nonneg_left h5 (mul_nonneg exc_101 exc_101)
      linarith
    linarith
  have hlast : (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
    have h_lt_680 : 0 < lo := by linarith
    have h_ne_zero_861 : 0 < (q₀ : ℝ) ^ ⌈x⌉₊ := pow_pos h_lt_1326 _
    have h_lt_325 : 0 < lo ^ 3 := pow_pos h_lt_680 3
    rw [← Real.log_le_log_iff (mul_pos h_ne_zero_861 h_lt_325) hq, Real.log_mul h_ne_zero_861.ne' h_lt_325.ne', Real.log_pow,
      Real.log_pow]
    have hn : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
    have hlq : Real.log q₀ ≤ 1 + C * (4 * t) := by
      have h1 : Real.log q₀ ≤ Real.log (2 * x ^ C) := Real.log_le_log h_lt_1326 h_arg_1884
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : C * Real.log x ≤ C * (4 * t) := mul_le_mul_of_nonneg_left h_loc_23286 (by linarith)
      linarith
    have h_lt_1202 : 0 ≤ Real.log q₀ := Real.log_nonneg tangent_size_one_of_height_axioms
    have h_loc_22453 : Real.log lo ≤ t ^ 2 := by linarith
    have h_le_350 : 1 + C * (4 * t) ≤ t ^ 2 := by
      have h4 : 4 * C + 10 ≤ t := by linarith
      have h5 : (4 * C + 10) * t ≤ t * t := mul_le_mul_of_nonneg_right h4 exc_101
      linarith
    have hA : (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * t ^ 2 := by
      calc (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * Real.log q₀ := mul_le_mul_of_nonneg_right hn h_lt_1202
        _ ≤ (x + 1) * t ^ 2 := by
          have hlt : Real.log (q₀ : ℝ) ≤ t ^ 2 := by linarith
          have h_loc_3325 : (0 : ℝ) ≤ x + 1 := by linarith
          exact mul_le_mul_of_nonneg_left hlt h_loc_3325
    have hfin : (x + 1) * t ^ 2 + 3 * t ^ 2 ≤ x ^ 2 := by
      rw [← analytic_estimate_of_local_bounds]
      have hs0 : (0 : ℝ) ≤ t ^ 2 := by positivity
      have hs : (100 : ℝ) ≤ t ^ 2 := by nlinarith only [h_loc_3078]
      have e1 : 4 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hs0
      have e2 : t ^ 2 * t ^ 2 ≤ t ^ 2 * t ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (mul_nonneg hs0 hs0)
        linarith
      have spe_100 : 2 * (t ^ 2 * t ^ 2 * t ^ 2) ≤ t ^ 2 * (t ^ 2 * t ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
      linarith
    push_cast
    linarith
  have hlo_156 : (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ exponential_estimate_1 d q₀ x a := by
    rw [int_109]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ tangent_size_one_of_height_axioms (by omega)) h_le_530
  have h_loc_5274 : ((q₀ : ℝ) ^ 2) ^ d ≤ exponential_estimate_1 d q₀ x a := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ tangent_size_one_of_height_axioms (by omega)) h_loc_19606
  have h12 : (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ exponential_estimate_1 d q₀ x a := by
    have hdn : d < 2 ^ d := by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_2 d
    have has_deriv_at_linear_mul_difference : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hdn.le
    calc (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ d * (q₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans has_deriv_at_linear_mul_difference (pow_le_pow_left₀ (by norm_num) h_loc_20234 d)) (by positivity)
      _ = (q₀ : ℝ) ^ (d + 2) := by ring
      _ ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ tangent_size_one_of_height_axioms (by omega)
      _ ≤ exponential_estimate_1 d q₀ x a := h_loc_19606
  have h13 : Real.log ((q₀ : ℝ) ^ 2) ≤ exponential_estimate_1 d q₀ x a := by
    have h1 := Real.log_le_sub_one_of_pos (pow_pos h_lt_1326 2)
    have h2 : (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ tangent_size_one_of_height_axioms (by omega)
    linarith
  refine ⟨hE, by linarith, h_loc_21712, by linarith, by linarith, by linarith, h_le_3644, by linarith, hxq, hlo_156, h_loc_5274,
    h12, h13, hlast⟩

end ExtendedRiemannHypothesis_1.GaloisIntegers
