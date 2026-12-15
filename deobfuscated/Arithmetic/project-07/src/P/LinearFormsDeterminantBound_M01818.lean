module
public import P.OneLeAndLeSixthPower_M30361
public import P.ScaledPolynomialEstimate_M28827

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace IntegerSeparation

theorem one_le_abs_sub_of_int_ne {x y : ℤ} (h : x ≠ y) : (1 : ℝ) ≤ |(x : ℝ) - y| := by
  have h' : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h'' : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h'
  simpa using h''

theorem quadratic_coeff_abs_le {q₀ q₁ q₂ a b X : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : 1 ≤ |a - b|)
    (h₀ : |q₀| ≤ X) (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X)
    (h₂ : |q₀ + q₁ * b + q₂ * b ^ 2| ≤ |b| * X) : |q₂| ≤ 3 * X := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; norm_num at hb
  have h_loc_2765 : a - b ≠ 0 := by intro h; rw [h] at hab; norm_num at hab
  have h_ne_zero_932 : b - a ≠ 0 := by intro h; apply h_loc_2765; linarith
  have local_valuation_transfer_of_variable_family : q₂ = q₀ / (a * b) + (q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b)) +
      (q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a)) := by
    field_simp
    ring
  have t₀ : |q₀ / (a * b)| ≤ X := by
    rw [abs_div, abs_mul]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans h₀
  have t₁ : |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| ≤ X := by
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hab (mul_nonneg hX (abs_nonneg a))
    linarith
  have t₂ : |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| ≤ X := by
    have hba : 1 ≤ |b - a| := by rwa [abs_sub_comm]
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hba (mul_nonneg hX (abs_nonneg b))
    linarith
  rw [local_valuation_transfer_of_variable_family]
  calc _ ≤ |q₀ / (a * b)| + |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| +
        |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| := abs_add_three _ _ _
    _ ≤ 3 * X := by linarith

theorem abs_linear_coeff_le {q₀ q₁ q₂ a X : ℝ} (ha : 1 ≤ |a|) (h₀ : |q₀| ≤ X)
    (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X) : |q₁| ≤ 2 * X + |q₂| * |a| := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have local_valuation_transfer_of_variable_family : q₁ * a = (q₀ + q₁ * a + q₂ * a ^ 2) - q₀ - q₂ * a ^ 2 := by ring
  have h : |q₁| * |a| ≤ |a| * X + X + |q₂| * |a| ^ 2 := by
    rw [← abs_mul, local_valuation_transfer_of_variable_family]
    calc _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2 - q₀| + |q₂ * a ^ 2| := abs_sub _ _
      _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2| + |q₀| + |q₂ * a ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_pow]; linarith
  have ha0 : 0 < |a| := by linarith
  have h_loc_2332 : X ≤ |a| * X := le_mul_of_one_le_left hX ha
  have h' : |q₁| * |a| ≤ (2 * X + |q₂| * |a|) * |a| := by nlinarith
  exact le_of_mul_le_mul_right h' ha0

theorem perturbed_series_local_estimate {γ : ℕ → ℕ → ℝ} (hγ : iterated_polynomial_condition_1 γ 48) {r e : ℝ} (he : 0 < e) (K₂ : ℝ)
    (hK₂ : 1 ≤ K₂) : ∃ padic_subfield : ℝ, 0 ≤ padic_subfield ∧ ∀ s u₀ v₀ a b : ℝ, 1 ≤ s → admissible_real_parameters e s u₀ v₀ →
      |bivariate_series_value (bivariate_weight_1 r + γ) u₀ v₀| ≤ s ^ 27 →
      |bivariate_series_value (bivariate_weight_1 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 → 1 ≤ |a| → |a| ≤ s ^ 12 →
      |b| ≤ K₂ * |a| * s ^ 6 →
      |transform_polynomial_atlas (bivariate_weight_1 r + γ) 1 0 u₀ v₀ * a + transform_polynomial_atlas (bivariate_weight_1 r + γ) 0 1 u₀ v₀ * b| ≤
        padic_subfield * a ^ 2 * s ^ 30 := by
  have hW : iterated_polynomial_condition_1 (bivariate_weight_1 r + γ) 54 := (bivariate_weight_ideal_condition r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  set C : ℝ := 20 * homogeneous_coefficient_bound (bivariate_weight_1 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 with hC
  have analytic_geometry : 0 ≤ C := by have := homogeneous_coefficient_bound_nonneg (bivariate_weight_1 r + γ); positivity
  refine ⟨C + 2, by linarith, ?_⟩
  intro s u₀ v₀ a b hs height_bound_scaled_monomial h0 h1 harnack_imaginary_part ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at harnack_imaginary_part
  have h_lt_942 : 0 < |a| := by linarith
  obtain ⟨hu, wed_100⟩ := height_bound_scaled_monomial.abs_coeff_le_norm_sum he hs
  have hm : |b / a| ≤ K₂ * s ^ 6 := by
    rw [abs_div, div_le_iff₀ h_lt_942]
    linarith
  have key := weighted_polynomial_estimate_1 hW (N := 2) (by norm_num) hK hK₂ hs hu wed_100 hm ha
  rw [linear_part_along_slope, div_mul_cancel₀ b ha0] at key
  norm_num at key
  have coefficient_linear_map_3 :
      (transform_polynomial_atlas (bivariate_weight_1 r + γ) 1 0 u₀ v₀
          + transform_polynomial_atlas (bivariate_weight_1 r + γ) 0 1 u₀ v₀ * (b / a)) * a
        = transform_polynomial_atlas (bivariate_weight_1 r + γ) 1 0 u₀ v₀ * a
          + transform_polynomial_atlas (bivariate_weight_1 r + γ) 0 1 u₀ v₀ * b := by
    field_simp
  rw [coefficient_linear_map_3] at key
  have hCe : 20 * homogeneous_coefficient_bound (bivariate_weight_1 r + γ) * (1 + e⁻¹) ^ 7 * K₂ ^ 3 = C := by rw [hC, one_div]
  rw [hCe] at key
  have polynomial_differentiation : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have h_le_7444 : s ^ 27 ≤ a ^ 2 * s ^ 30 := by
    calc s ^ 27 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ a ^ 2 * s ^ 30 := le_mul_of_one_le_left (by positivity) polynomial_differentiation
  rw [abs_le] at key h0 h1 ⊢
  constructor <;> nlinarith [key.1, key.2, h0.1, h0.2, h1.1, h1.2]

theorem linear_forms_determinant_bound {a a' b b' h_arg_3246 h_arg_13265 padic_subfield c s r e : ℝ} (hs : 0 < s) (h_le_8499 : 0 ≤ padic_subfield)
    (twisted_real_part_cosine_bound : 0 < r * e ^ 2) (h₁ : |h_arg_3246 * a + h_arg_13265 * b| ≤ padic_subfield * a ^ 2 * s ^ 30)
    (h₂ : |h_arg_3246 * a' + h_arg_13265 * b'| ≤ padic_subfield * a' ^ 2 * s ^ 30) (hT : r * e ^ 2 * s ^ 36 ≤ |h_arg_13265|)
    (ha : |a| ≤ c * s ^ 2) (ha' : |a'| ≤ c * s ^ 2) (hc : 2 * padic_subfield * c ^ 3 ≤ r * e ^ 2 / 2) :
    |a * b' - a' * b| ≤ 1 / 2 := by
  have dif_105 : (a * b' - a' * b) * h_arg_13265 =
      a * (h_arg_3246 * a' + h_arg_13265 * b') - a' * (h_arg_3246 * a + h_arg_13265 * b) := by ring
  have h_loc_15935 : 0 ≤ c * s ^ 2 := (abs_nonneg a).trans ha
  have e₁ : a' ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a']; gcongr
  have e₂ : a ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a]; gcongr
  have h_le_128 : |a| * a' ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a| * a' ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have h_le_8478 : |a'| * a ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a'| * a ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have k₁ : |a * b' - a' * b| * |h_arg_13265| ≤ 2 * padic_subfield * c ^ 3 * s ^ 36 := by
    rw [← abs_mul, dif_105]
    calc _ ≤ |a * (h_arg_3246 * a' + h_arg_13265 * b')| + |a' * (h_arg_3246 * a + h_arg_13265 * b)| := abs_sub _ _
      _ ≤ |a| * (padic_subfield * a' ^ 2 * s ^ 30) + |a'| * (padic_subfield * a ^ 2 * s ^ 30) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = padic_subfield * s ^ 30 * (|a| * a' ^ 2 + |a'| * a ^ 2) := by ring
      _ ≤ padic_subfield * s ^ 30 * (c ^ 3 * s ^ 6 + c ^ 3 * s ^ 6) := by gcongr
      _ = 2 * padic_subfield * c ^ 3 * s ^ 36 := by ring
  have k₂ : |a * b' - a' * b| * (r * e ^ 2 * s ^ 36) ≤ (1 / 2) * (r * e ^ 2 * s ^ 36) := by
    calc _ ≤ |a * b' - a' * b| * |h_arg_13265| := by gcongr
      _ ≤ 2 * padic_subfield * c ^ 3 * s ^ 36 := k₁
      _ ≤ (r * e ^ 2 / 2) * s ^ 36 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k₂ (by positivity)

theorem quadratic_interpolation_estimate {H₀ H₁ H₂ p₁ p₂ a a' c s C₃ : ℝ} (hs : 1 ≤ s) (hc1 : c ≤ 1) (h_loc_13037 : 0 ≤ C₃)
    (harnack_imaginary_part : 1 ≤ |a|) (h_le_3927 : 1 ≤ |a'|) (idempotent_1 : 1 ≤ |a - a'|) (ha : |a| ≤ c * s ^ 2)
    (ha' : |a'| ≤ c * s ^ 2) (h₀ : |H₀| ≤ s ^ 27) (h₁ : |H₁| ≤ s ^ 27) (h₂ : |H₂| ≤ s ^ 27)
    (j₁ : |H₁ - (H₀ + p₁ * a + p₂ * a ^ 2)| ≤ C₃ * |a| ^ 3 * s ^ 18)
    (j₂ : |H₂ - (H₀ + p₁ * a' + p₂ * a' ^ 2)| ≤ C₃ * |a'| ^ 3 * s ^ 18)
    (h_le_6222 : 5 * (1 + C₃) ≤ s) : |p₁| ≤ s ^ 33 ∧ |p₂| ≤ 3 * ((1 + C₃) * s ^ 27) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s ^ 27 + C₃ * s ^ 22 := ⟨_, rfl⟩
  have hq : ∀ t H : ℝ, 1 ≤ |t| → |t| ≤ c * s ^ 2 → |H| ≤ s ^ 27 →
      |H - (H₀ + p₁ * t + p₂ * t ^ 2)| ≤ C₃ * |t| ^ 3 * s ^ 18 →
      |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |t| * X := by
    intro t H mem_base_of_mem_dvr_localizations ht hH hj
    have polynomial_criterion_of_level_bounds : |t| ^ 2 ≤ s ^ 4 := by
      calc |t| ^ 2 ≤ (c * s ^ 2) ^ 2 := by gcongr
        _ ≤ (1 * s ^ 2) ^ 2 := by gcongr; linarith [abs_nonneg t]
        _ = s ^ 4 := by ring
    have hQ : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ s ^ 27 + C₃ * |t| ^ 3 * s ^ 18 := by
      have := abs_sub_abs_le_abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
      rw [sub_sub_cancel] at this
      have h' : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |H| + |H - (H₀ + p₁ * t + p₂ * t ^ 2)| := by
        have := abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
        rwa [sub_sub_cancel] at this
      linarith
    have hst : s ^ 27 ≤ |t| * s ^ 27 := le_mul_of_one_le_left (by positivity) mem_base_of_mem_dvr_localizations
    have hC : C₃ * |t| ^ 3 * s ^ 18 ≤ |t| * (C₃ * s ^ 22) := by
      calc C₃ * |t| ^ 3 * s ^ 18 = |t| * (C₃ * |t| ^ 2 * s ^ 18) := by ring
        _ ≤ |t| * (C₃ * s ^ 4 * s ^ 18) := by gcongr
        _ = |t| * (C₃ * s ^ 22) := by ring
    rw [hX]
    nlinarith
  have hq₁ := hq a H₁ harnack_imaginary_part ha h₁ j₁
  have hq₂ := hq a' H₂ h_le_3927 ha' h₂ j₂
  have h_loc_24386 : |H₀| ≤ X := by
    have : 0 ≤ C₃ * s ^ 22 := by positivity
    linarith
  have hp₂ : |p₂| ≤ 3 * X := quadratic_coeff_abs_le harnack_imaginary_part h_le_3927 idempotent_1 h_loc_24386 hq₁ hq₂
  have hp₁ : |p₁| ≤ 2 * X + |p₂| * |a| := abs_linear_coeff_le harnack_imaginary_part h_loc_24386 hq₁
  have hXs : X ≤ (1 + C₃) * s ^ 27 := by
    have : s ^ 22 ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
    have : C₃ * s ^ 22 ≤ C₃ * s ^ 27 := by gcongr
    linarith
  have h_le_6780 : 0 ≤ X := (abs_nonneg _).trans h_loc_24386
  refine ⟨?_, by linarith⟩
  have h_le_1065 : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hac : |a| ≤ s ^ 2 := by
    calc |a| ≤ c * s ^ 2 := ha
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
  have hX1 : X ≤ X * s ^ 2 := le_mul_of_one_le_right h_le_6780 (one_le_pow₀ hs)
  have hpa : |p₂| * |a| ≤ 3 * X * s ^ 2 := by
    calc |p₂| * |a| ≤ (3 * X) * s ^ 2 := by gcongr
      _ = 3 * X * s ^ 2 := by ring
  calc |p₁| ≤ 5 * X * s ^ 2 := by linarith
    _ ≤ 5 * ((1 + C₃) * s ^ 27) * s ^ 2 := by gcongr
    _ = (5 * (1 + C₃)) * s ^ 29 := by ring
    _ ≤ s ^ 4 * s ^ 29 := by gcongr; linarith
    _ = s ^ 33 := by ring

theorem translated_point_comparison {γ : ℕ → ℕ → ℝ} (hγ : iterated_polynomial_condition_1 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ s u₀ v₀ a b a' b' : ℝ, s₀ ≤ s →
      admissible_real_parameters e s u₀ v₀ → admissible_real_parameters e s (u₀ + a) (v₀ + b) → admissible_real_parameters e s (u₀ + a') (v₀ + b') →
      |bivariate_series_value (bivariate_weight_1 r + γ) u₀ v₀| ≤ s ^ 27 →
      |bivariate_series_value (bivariate_weight_1 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 →
      |bivariate_series_value (bivariate_weight_1 r + γ) (u₀ + a') (v₀ + b')| ≤ s ^ 27 →
      1 ≤ |a| → 1 ≤ |a'| → 1 ≤ |a - a'| → |a| ≤ c * s ^ 2 → |a'| ≤ c * s ^ 2 →
      (|a * b' - a' * b| ≤ 1 / 2 → a * b' - a' * b = 0) → False := by
  obtain ⟨K₂, s₁, hK₂, hs₁, h_le_7000⟩ := exists_local_series_bound hγ hr he
  obtain ⟨s₃, hs₃, h_loc_17015⟩ := first_derivative_lower_bound hγ hr he
  obtain ⟨padic_subfield, h_le_8499, coefficient_linear_map_3⟩ := perturbed_series_local_estimate hγ (r := r) he K₂ hK₂
  obtain ⟨κ, s₄, hκ, hs₄, h_le_2740⟩ := directional_derivative_upper_bound hγ hr he
  have hW : iterated_polynomial_condition_1 (bivariate_weight_1 r + γ) 54 := (bivariate_weight_ideal_condition r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  obtain ⟨C₃, h_loc_13037⟩ : ∃ C : ℝ, C = 20 * homogeneous_coefficient_bound (bivariate_weight_1 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 :=
    ⟨_, rfl⟩
  have h_le_3052 : 0 ≤ C₃ := by rw [h_loc_13037]; have := homogeneous_coefficient_bound_nonneg (bivariate_weight_1 r + γ); positivity
  have twisted_real_part_cosine_bound : 0 < r * e ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (r * e ^ 2 / (4 * (padic_subfield + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have nor_101 : c ≤ r * e ^ 2 / (4 * (padic_subfield + 1)) := hc ▸ min_le_right _ _
  have hc3 : 2 * padic_subfield * c ^ 3 ≤ r * e ^ 2 / 2 := by
    have h4 : 4 * (padic_subfield + 1) * c ≤ r * e ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at nor_101; linarith
    have : c ^ 3 ≤ c := by
      calc c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by norm_num)
        _ = c := pow_one c
    calc 2 * padic_subfield * c ^ 3 ≤ 2 * padic_subfield * c := by gcongr
      _ ≤ 2 * (padic_subfield + 1) * c := by gcongr; linarith
      _ = (4 * (padic_subfield + 1) * c) / 2 := by ring
      _ ≤ r * e ^ 2 / 2 := by gcongr
  have h3 : 0 ≤ 3 * (1 + C₃) / κ := by positivity
  refine ⟨c, 1 + s₁ + s₃ + s₄ + 3 * (1 + C₃) / κ + 5 * (1 + C₃), hc0, by linarith, ?_⟩
  intro s u₀ v₀ a b a' b' hs hb₀ hb₁ hb₂ hv₀ hv₁ hv₂ harnack_imaginary_part h_le_3927 idempotent_1 ha ha' hD
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : c * s ^ 2 ≤ s ^ 12 := by
    calc c * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 12 := pow_le_pow_right₀ hs1 (by norm_num)
  obtain ⟨hu, wed_100⟩ := hb₀.abs_coeff_le_norm_sum he hs1
  have qua_113 : |b| ≤ K₂ * |a| * s ^ 6 := by
    have := h_le_7000 s u₀ v₀ (u₀ + a) (v₀ + b) (by linarith) hb₀ hb₁ hv₀ hv₁ (by simpa using harnack_imaginary_part)
      (by simpa using ha.trans hcs)
    simpa using this
  have h_loc_6774 : |b'| ≤ K₂ * |a'| * s ^ 6 := by
    have := h_le_7000 s u₀ v₀ (u₀ + a') (v₀ + b') (by linarith) hb₀ hb₂ hv₀ hv₂ (by simpa using h_le_3927)
      (by simpa using ha'.trans hcs)
    simpa using this
  have hl₁ := coefficient_linear_map_3 s u₀ v₀ a b hs1 hb₀ hv₀ hv₁ harnack_imaginary_part (ha.trans hcs) qua_113
  have hl₂ := coefficient_linear_map_3 s u₀ v₀ a' b' hs1 hb₀ hv₀ hv₂ h_le_3927 (ha'.trans hcs) h_loc_6774
  have hT := h_loc_17015 s u₀ v₀ (by linarith) hb₀ hv₀
  have hD0 : a * b' - a' * b = 0 := hD (linear_forms_determinant_bound hs0 h_le_8499 twisted_real_part_cosine_bound hl₁ hl₂ hT ha ha' hc3)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at harnack_imaginary_part
  have h_lt_942 : 0 < |a| := by linarith
  obtain ⟨m, h_loc_5267⟩ : ∃ m : ℝ, m = b / a := ⟨_, rfl⟩
  have hmb : m * a = b := by rw [h_loc_5267]; exact div_mul_cancel₀ b ha0
  have h_le_7287 : m * a' = b' := by
    rw [h_loc_5267, div_mul_eq_mul_div, div_eq_iff ha0]; linarith
  have hm : |m| ≤ K₂ * s ^ 6 := by
    rw [h_loc_5267, abs_div, div_le_iff₀ h_lt_942]; linarith
  have j₁ := weighted_polynomial_estimate_1 hW (N := 3) (by norm_num) hK hK₂ hs1 hu wed_100 hm (ha.trans hcs)
  have j₂ := weighted_polynomial_estimate_1 hW (N := 3) (by norm_num) hK hK₂ hs1 hu wed_100 hm (ha'.trans hcs)
  rw [quadratic_directional_expansion, hmb, ← h_loc_13037] at j₁
  rw [quadratic_directional_expansion, h_le_7287, ← h_loc_13037] at j₂
  obtain ⟨hp₁, hp₂⟩ := quadratic_interpolation_estimate hs1 hc1 h_le_3052 harnack_imaginary_part h_le_3927 idempotent_1 ha ha' hv₀ hv₁ hv₂ j₁ j₂
    (by linarith)
  have hκs := h_le_2740 s u₀ v₀ m (by linarith) hb₀ hv₀ hp₁
  have h_le_7763 : 3 * (1 + C₃) / κ < s ^ 3 := by
    have : s ≤ s ^ 3 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  rw [div_lt_iff₀ hκ] at h_le_7763
  have : 3 * ((1 + C₃) * s ^ 27) < κ * s ^ 30 := by
    calc 3 * ((1 + C₃) * s ^ 27) = 3 * (1 + C₃) * s ^ 27 := by ring
      _ < s ^ 3 * κ * s ^ 27 := by gcongr
      _ = κ * s ^ 30 := by ring
  linarith

theorem integer_det_eq_zero_of_small (x₁ y₁ x₂ y₂ : ℤ) (h : |(x₁ : ℝ) * y₂ - x₂ * y₁| ≤ 1 / 2) :
    (x₁ : ℝ) * y₂ - x₂ * y₁ = 0 := by
  have hc : ((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ) = (x₁ : ℝ) * y₂ - x₂ * y₁ := by push_cast; ring
  rw [← hc] at h ⊢
  by_contra eva_108
  have h0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by exact_mod_cast eva_108
  have h1 : (1 : ℝ) ≤ |((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  linarith

end IntegerSeparation

open IntegerSeparation in
theorem polynomial_values_hypothesis_holds : polynomial_values_hypothesis := by
  intro g r e hr he hg
  obtain ⟨c, s₀, hc, hs₀, H⟩ := translated_point_comparison (ideal_condition_of_weighted_support hg) (r := (r : ℝ)) (by exact_mod_cast hr) he
  refine ⟨c, s₀ ^ 12, hc, fun Y hY z hinj h_mem_156 height_bound_scaled_monomial => ?_⟩
  by_contra eva_108
  simp only [not_exists, not_lt] at eva_108
  have h_mem_1528 : 0 ≤ Y := le_trans (by positivity) hY
  obtain ⟨s, h_arg_579⟩ : ∃ s : ℝ, s = Y ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := h_arg_579 ▸ Real.rpow_nonneg h_mem_1528 _
  have ten_101 : ∀ (n : ℕ) (x : ℝ), x = n / 12 → Y ^ x = s ^ n := by
    intro n x hx
    rw [h_arg_579, ← Real.rpow_natCast, ← Real.rpow_mul h_mem_1528, hx]
    congr 1
    ring
  have h_loc_22597 : Y = s ^ 12 := by rw [← ten_101 12 1 (by norm_num), Real.rpow_one]
  have h_lt_382 : Y ^ (1 / 6 : ℝ) = s ^ 2 := ten_101 2 _ (by norm_num)
  have h32 : Y ^ (3 / 2 : ℝ) = s ^ 18 := ten_101 18 _ (by norm_num)
  have h_loc_18967 : Y ^ (9 / 4 : ℝ) = s ^ 27 := ten_101 27 _ (by norm_num)
  have hs : s₀ ≤ s := by
    rw [h_loc_22597] at hY
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hY
  rw [h_lt_382] at h_mem_156
  rw [h32, h_loc_22597] at height_bound_scaled_monomial
  rw [h_loc_18967] at eva_108
  have h_le_1486 : ∀ i, admissible_real_parameters e s ((z i).1 : ℝ) ((z i).2 : ℝ) := height_bound_scaled_monomial
  have com_102 : ∀ i, |bivariate_series_value (bivariate_weight_1 r + indexed_polynomial_coeff g) ((z i).1 : ℝ) ((z i).2 : ℝ)| ≤ s ^ 27 := by
    intro i
    rw [← transfer_of_surjective_reindexing hg]
    exact eva_108 i
  have hne' : ∀ i j : Fin 3, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij h => hij (hinj h)
  have hw : ∀ i j, |((z i).1 : ℝ) - (z j).1| ≤ c * s ^ 2 := fun i j =>
    abs_sub_le_iff.mpr ⟨h_mem_156 i j, h_mem_156 j i⟩
  refine H s ((z 0).1) ((z 0).2) (((z 1).1 : ℝ) - (z 0).1) (((z 1).2 : ℝ) - (z 0).2)
    (((z 2).1 : ℝ) - (z 0).1) (((z 2).2 : ℝ) - (z 0).2) hs (h_le_1486 0) ?_ ?_ (com_102 0) ?_ ?_
    (one_le_abs_sub_of_int_ne (hne' 1 0 (by decide))) (one_le_abs_sub_of_int_ne (hne' 2 0 (by decide)))
    ?_ (hw 1 0) (hw 2 0) ?_
  · convert h_le_1486 1 using 1 <;> ring
  · convert h_le_1486 2 using 1 <;> ring
  · convert com_102 1 using 3 <;> ring
  · convert com_102 2 using 3 <;> ring
  · convert one_le_abs_sub_of_int_ne (hne' 1 2 (by decide)) using 2
    ring
  · intro h
    have := integer_det_eq_zero_of_small ((z 1).1 - (z 0).1) ((z 1).2 - (z 0).2) ((z 2).1 - (z 0).1)
      ((z 2).2 - (z 0).2)
    push_cast at this
    exact this h

end w_arith.Deduction_1.BinaryValues_1
