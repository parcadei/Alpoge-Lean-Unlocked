module
public import P.ScaleStepHypotheses_M34784
public import P.SevenLeScale_M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125

set_option maxHeartbeats 800000 in
theorem ultrascale_power_estimate : ∀ (C₀ c : ℕ) (ϑ K B : ℝ), 0 < ϑ → 1 ≤ C₀ → 1 ≤ c → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ {ce : ℕ} {b₀ b a x : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ},
    x₀ ≤ x → FiniteEntropy_1.UltrascalePowerBounds ce (c * ⌈b⌉₊) B x sc h → x ^ ϑ ≤ sc.n → (sc.n : ℝ) ≤ x ^ (0.95 : ℝ) →
    2 ≤ b₀ → b₀ ≤ b → a ≤ b → x ^ (-a) ≤ η → η ≤ x ^ (-(C₀ * b₀)) → (M : ℝ) ≤ x ^ b →
    ScaleStepHypotheses ce c C₀ B x (x ^ b₀) (x ^ b) sc h η M ∧
      K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 ≤ sc.n := by
  intro C₀ c ϑ K B theta_pos_1 hC₀ hc
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 / ϑ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 + 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hK1 : 1 ≤ |K| + 1 := by linarith [abs_nonneg K]
  have hB1 : 1 ≤ B ^ 2 + 1 := by linarith [sq_nonneg B]
  have hD1 : 1 ≤ (D + 1) ^ 4 := one_le_pow₀ (by linarith)
  have h_loc_1639 : D ≤ (D + 1) ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ D + 1) (by norm_num))
  have h_loc_20404 : |B| ≤ B ^ 2 + 1 := by nlinarith [sq_abs B, abs_nonneg B]
  have hP0 : 0 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by positivity
  have h_le_389 : 2 ≤ R := by rw [hR]; linarith
  refine ⟨max (max 100 (20 * (|B| + 1))) (R ^ (8 / ϑ)),
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ce b₀ b a x sc h η M hx hS hnl h_loc_6260 hb₀ h_le_3211 hab h_mem_1700 h_mem_151 hM
  have h_loc_2944 : 100 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : 20 * (|B| + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxR : R ^ (8 / ϑ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_lt_325 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_2899 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x ^ (ϑ / 8) := ⟨_, rfl⟩
  have h_mem_55 : R ≤ u := by
    have h1 : (R ^ (8 / ϑ)) ^ (ϑ / 8) ≤ x ^ (ϑ / 8) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hxR (by positivity)
    rwa [← Real.rpow_mul (by linarith), show 8 / ϑ * (ϑ / 8) = 1 by field_simp, Real.rpow_one, ← hu] at h1
  have hu1 : 1 ≤ u := by linarith
  have h_loc_4062 : Real.log x ≤ D * u := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (ϑ / 8) by positivity)
    rw [Real.log_rpow hx0, ← hu] at h1
    calc Real.log x = D * (ϑ / 8 * Real.log x) := by rw [hD]; field_simp
      _ ≤ D * u := mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have h_le_3879 : x ^ ϑ = u ^ 8 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have h_le_8244 : u ^ 2 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_le_3067 : u ^ 5 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_le_6519 : u ^ 8 ≤ sc.n := h_le_3879 ▸ hnl
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hS.scale_pow_le_2
  have h_loc_16353 : 0 < h * sc.T := by positivity
  have h_le_4130 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hceil : (2 : ℝ) ≤ ⌈b⌉₊ := le_trans (by linarith) (Nat.le_ceil b)
  have hk : ((c * ⌈b⌉₊ : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
    have h1 : (h * sc.T) ^ (c * ⌈b⌉₊) ≤ sc.Y := hS.lower_scale_ge.trans sc.lower_scale_le_height
    have h2 := Real.log_le_log (pow_pos h_loc_16353 _) h1
    rwa [Real.log_pow] at h2
  have h_loc_22259 : Real.log sc.Y ≤ |B| * Real.log x :=
    hS.log_scale_le_3.trans (mul_le_mul_of_nonneg_right (le_abs_self B) h_lt_325)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcb : (c : ℝ) ≤ ((c * ⌈b⌉₊ : ℕ) : ℝ) := by
    push_cast; nlinarith
  have h_le_123 : c * Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (mul_le_mul_of_nonneg_right hcb h_le_4130).trans (hk.trans h_loc_22259)
  have h_le_2736 : Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (le_mul_of_one_le_left h_le_4130 hc1).trans h_le_123
  have h_le_404 : 0 ≤ |B| * Real.log x := mul_nonneg (abs_nonneg B) h_lt_325
  have h_le_4635 : |B| * D ≤ R := by
    have h1 : |B| * D ≤ (B ^ 2 + 1) * (D + 1) ^ 4 := mul_le_mul h_loc_20404 h_loc_1639 hD0.le (by positivity)
    have h2 : (B ^ 2 + 1) * (D + 1) ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hK1
    rw [hR]; linarith
  have h_le_5258 : |B| * Real.log x ≤ sc.n := by
    calc |B| * Real.log x ≤ |B| * (D * u) := mul_le_mul_of_nonneg_left h_loc_4062 (abs_nonneg B)
      _ = (|B| * D) * u := by ring
      _ ≤ u * u := mul_le_mul_of_nonneg_right (h_le_4635.trans h_mem_55) (by linarith)
      _ = u ^ 2 := by ring
      _ ≤ sc.n := h_le_8244.trans h_le_6519
  have h_le_412 : Real.log x ≤ 20 * x ^ (0.05 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (0.05 : ℝ) by positivity)
    rw [Real.log_rpow hx0] at h1
    linarith
  have hx2 : x * x = x ^ (2 : ℕ) := by ring
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ (2 : ℕ) := by
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have hxx : x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    calc (sc.n : ℝ) * Real.log sc.Y ≤ sc.n * (|B| * Real.log x) := mul_le_mul_of_nonneg_left h_loc_22259 form_nonneg_of_mem
      _ ≤ x ^ (0.95 : ℝ) * (|B| * Real.log x) := mul_le_mul_of_nonneg_right h_loc_6260 h_le_404
      _ ≤ x ^ (0.95 : ℝ) * (|B| * (20 * x ^ (0.05 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_412 (abs_nonneg B)) (by positivity)
      _ = 20 * |B| * (x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ)) := by ring
      _ = 20 * |B| * x := by rw [hxx]
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      _ = x ^ (2 : ℕ) := hx2
  have h_le_361 : Real.log (h * sc.T) ≤ x ^ (2 : ℕ) := by
    rw [← hx2]
    calc Real.log (h * sc.T) ≤ |B| * Real.log x := h_le_2736
      _ ≤ |B| * x := mul_le_mul_of_nonneg_left h_le_2899 (abs_nonneg B)
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have h_le_7349 : ∀ {t : ℝ}, 2 ≤ t → x ^ (2 : ℕ) ≤ x ^ t := fun ht => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_loc_14267 := h_le_7349 hb₀
  have h_loc_18949 := h_le_7349 (hb₀.trans h_le_3211)
  have h_loc_18083 : (100 : ℝ) ≤ x ^ (2 : ℕ) := by nlinarith
  have h_lt_154 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_mem_1700
  have hcle : c ≤ c * ⌈b⌉₊ := Nat.le_mul_of_pos_right c (by exact_mod_cast (show (0 : ℝ) < ⌈b⌉₊ by linarith))
  have exists_square_parameter_configuration : matrix_family_prime_weight_condition.UltrascaleParameterBounds c (x ^ b) sc h η M :=
    { ge := h_loc_18083.trans h_loc_18949
      pow_le := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        refine le_trans ?_ hS.hundred_le_thirtieth_power
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        push_cast
        rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil b) (by positivity)
      names := hM
      eta := by
        have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_mem_1700
        rw [Real.rpow_neg hx0.le, inv_inv] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 hab)
      log_growth_bound_1 := h_loc_24771.trans h_loc_18949
      hT := h_le_361.trans h_loc_18949
      coeff_gap_sub_one := h_lt_154
      error_le_inv_two_pow := by
        refine h_mem_151.trans (le_trans (Real.rpow_le_rpow_of_exponent_le hx1
          (show -((C₀ : ℝ) * b₀) ≤ -2 by
            have : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
            nlinarith)) ?_)
        rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
        exact inv_anti₀ (by norm_num) (by nlinarith)
      measure_eq_of_bound := by
        have h1 : (2 : ℝ) ≤ sc.n := le_trans (by linarith) (((le_self_pow₀ hu1 (by norm_num)).trans h_le_6519))
        exact_mod_cast h1 }
  refine ⟨⟨LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx1 hcle hS, exists_square_parameter_configuration, h_loc_18083.trans h_loc_14267, Real.rpow_le_rpow_of_exponent_le hx1 h_le_3211,
    h_lt_154, ?_, h_loc_24771.trans h_loc_14267, h_le_361.trans h_loc_14267, h_le_123.trans h_le_5258⟩, ?_⟩
  · rw [← Real.rpow_mul hx0.le, show b₀ * -(C₀ : ℝ) = -(C₀ * b₀) by ring]; exact h_mem_151
  ·
    have hsq : Real.log (h * sc.T) ^ 2 ≤ (|B| * Real.log x) ^ 2 := pow_le_pow_left₀ h_le_4130 h_le_2736 2
    have exponential_coordinates : Real.log x ^ 4 ≤ (D * u) ^ 4 := pow_le_pow_left₀ h_lt_325 h_loc_4062 4
    have h_le_5697 : |K| * B ^ 2 * D ^ 4 ≤ R := by
      have h1 : |K| ≤ |K| + 1 := by linarith
      have h2 : B ^ 2 ≤ B ^ 2 + 1 := by linarith
      have h3 : D ^ 4 ≤ (D + 1) ^ 4 := pow_le_pow_left₀ hD0.le (by linarith) 4
      have h4 : |K| * B ^ 2 * D ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 :=
        mul_le_mul (mul_le_mul h1 h2 (sq_nonneg B) (by positivity)) h3 (by positivity) (by positivity)
      rw [hR]; linarith
    have h_lt_332 : 0 ≤ u ^ 4 := by positivity
    calc K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2
        ≤ |K| * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 := by
          gcongr; exact le_abs_self K
      _ ≤ |K| * Real.log x ^ 2 * (|B| * Real.log x) ^ 2 := by gcongr
      _ = |K| * B ^ 2 * Real.log x ^ 4 := by rw [mul_pow, sq_abs]; ring
      _ ≤ |K| * B ^ 2 * (D * u) ^ 4 := by gcongr
      _ = (|K| * B ^ 2 * D ^ 4) * u ^ 4 := by ring
      _ ≤ R * u ^ 4 := mul_le_mul_of_nonneg_right h_le_5697 h_lt_332
      _ ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right h_mem_55 h_lt_332
      _ = u ^ 5 := by ring
      _ ≤ sc.n := h_le_3067.trans h_le_6519

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
