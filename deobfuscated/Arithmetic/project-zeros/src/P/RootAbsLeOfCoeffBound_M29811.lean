module

public import Mathlib

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.RealLogEstimates

theorem le_sqrt_of_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have hs : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem sqrt_le_self_of_one_le {x : ℝ} (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x := Real.sqrt_sq (by linarith)

theorem monodromy_comparison_bound {k : ℕ} (hk : 1 ≤ k) {t P P' E₁ E₂ η' monodromy_comparison_condition : ℝ} (ht : 0 ≤ t) (hP' : 0 ≤ P')
    (h_loc_18133 : P' ≤ P) (h_loc_9427 : 0 ≤ E₁) (h_loc_11752 : 0 ≤ E₂) (hη : 0 ≤ η') (hei_109 : k * t * (P' - E₂) ≤ η')
    (h_subset_119 : monodromy_comparison_condition ≤ (k * (t * (P + E₁)) - η') * η' + (k * (t * (P + E₁)) - η') ^ 2 / (2 * k)) :
    monodromy_comparison_condition ≤ (k * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 + (k * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 ≤ P := hP'.trans h_loc_18133
  have hlo_200 : 0 ≤ (k : ℝ) * t := by positivity
  have h_loc_4242 : (k : ℝ) * (t * (P + E₁)) = k * t * (P + E₁) := by ring
  rw [h_loc_4242] at h_subset_119
  have h_loc_24386 : 0 ≤ (k : ℝ) * t * (P + E₁) := by positivity
  rcases le_or_gt ((k : ℝ) * t * (P + E₁)) η' with h | h
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ 0 := by
      have e : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) =
          ((k : ℝ) * t * (P + E₁) - η') * ((2 * k - 1) * η' + k * t * (P + E₁)) / (2 * k) := by
        field_simp
        ring
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      have : 0 ≤ (2 * (k : ℝ) - 1) * η' := mul_nonneg (by linarith) hη
      linarith
    have h2 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 := by
      have : 0 ≤ P ^ 2 - P' ^ 2 := by nlinarith
      positivity
    have h3 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by positivity
    linarith
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ ((k : ℝ) * t * (P + E₁) - η') ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have h3 : ((k : ℝ) * t) ^ 2 * (P' ^ 2 - 2 * P * E₂) ≤ η' ^ 2 := by
      rcases le_or_gt E₂ P' with h4 | h4
      · have h5 : 0 ≤ (k : ℝ) * t * (P' - E₂) := mul_nonneg hlo_200 (by linarith)
        have abv_100 : ((k : ℝ) * t * (P' - E₂)) ^ 2 ≤ η' ^ 2 := pow_le_pow_left₀ h5 hei_109 2
        have h7 : P' ^ 2 - 2 * P * E₂ ≤ (P' - E₂) ^ 2 := by nlinarith
        have h_loc_9582 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith
      · have h7 : P' ^ 2 - 2 * P * E₂ ≤ 0 := by nlinarith
        have h_loc_9582 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith [sq_nonneg η']
    have h_loc_102 : ((k : ℝ) * t * (P + E₁)) ^ 2 = ((k : ℝ) * t) ^ 2 * (P + E₁) ^ 2 := by ring
    nlinarith

theorem sqrt_sq_sub_le_max {S S' : ℝ} (neg_three_quarters_lt_im : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') :
    Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 ≤ max 0 (S - S') := by
  rcases le_or_gt 0 S' with hS' | hS'
  · rcases le_or_gt 0 S with hS | hS
    · rw [Real.sq_sqrt hS, Real.sq_sqrt hS']
      exact le_max_right _ _
    · rw [Real.sqrt_eq_zero'.2 hS.le, Real.sq_sqrt hS']
      calc (0 : ℝ) ^ 2 - S' ≤ 0 := by nlinarith
        _ ≤ max 0 (S - S') := le_max_left _ _
  · have h0 : Real.sqrt S' = 0 := Real.sqrt_eq_zero'.2 hS'.le
    have h1 : Real.sqrt S = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg _)
    calc Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 = 0 := by rw [h0, h1]; ring
      _ ≤ max 0 (S - S') := le_max_left _ _

theorem comparison_threshold_bound {k : ℕ} (hk : 1 ≤ k) {t S S' E₁ E₂ η' monodromy_comparison_condition Q : ℝ} (ht : 0 ≤ t) (h_loc_9427 : 0 ≤ E₁)
    (h_loc_11752 : 0 ≤ E₂) (hη : 0 ≤ η') (hei_109 : k * t * (Real.sqrt S' - E₂) ≤ η')
    (h_subset_119 : monodromy_comparison_condition ≤ (k * (t * (Real.sqrt S + E₁)) - η') * η' + (k * (t * (Real.sqrt S + E₁)) - η') ^ 2 / (2 * k))
    (neg_three_quarters_lt_im : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S)
    (h_loc_3952 : k * t * (S - S') / 2 ≤ Q) (hQ : 0 ≤ Q) :
    monodromy_comparison_condition ≤ k * t * Q + (k * t) ^ 2 * (Real.sqrt S * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have h1 := monodromy_comparison_bound hk ht (Real.sqrt_nonneg _) hle h_loc_9427 h_loc_11752 hη hei_109 h_subset_119
  have h2 := sqrt_sq_sub_le_max neg_three_quarters_lt_im
  have hl : 0 ≤ (k : ℝ) * t := by positivity
  have h4 : (k : ℝ) * t * max 0 (S - S') / 2 ≤ Q := by
    rcases le_total (S - S') 0 with h | h
    · rw [max_eq_left h]; simpa using hQ
    · rw [max_eq_right h]; exact h_loc_3952
  have h3 : ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2 ≤ k * t * Q := by
    calc ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2
        ≤ ((k : ℝ) * t) ^ 2 * max 0 (S - S') / 2 := by gcongr
      _ = k * t * ((k * t) * max 0 (S - S') / 2) := by ring
      _ ≤ k * t * Q := by gcongr
  linarith

theorem factor_quadratic_error {q M k' T h ϖ t s : ℝ} (hk' : k' ≠ 0) (hT : T ≠ 0) :
    q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k' =
      q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T)) := by
  field_simp
  ring

theorem div_le_scaled_sq {u k' h : ℝ} (hu : 0 < u) (h_loc_4498 : u ^ 30 / 4 ≤ k') :
    h ^ 2 / k' ≤ (2 * h / u ^ 15) ^ 2 := by
  have h_lt_1086 : 0 < k' := lt_of_lt_of_le (by positivity) h_loc_4498
  calc h ^ 2 / k' ≤ h ^ 2 / (u ^ 30 / 4) := div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) h_loc_4498
    _ = (2 * h / u ^ 15) ^ 2 := by field_simp; ring

theorem cubic_error_le_sq {u M k' T t s : ℝ} (hu1 : 1 ≤ u) (h_loc_8730 : M ≤ u ^ 3) (h_lt_1086 : 0 ≤ k')
    (h_loc_17627 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (polynomial_criterion_of_level_bounds : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    M * k' * s ^ 3 + k' * t ^ 2 / T ≤ (2 * t / u ^ 50) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have e1 : M * k' * s ^ 3 ≤ t ^ 2 / u ^ 100 := by
    rw [le_div_iff₀ (by positivity), polynomial_criterion_of_level_bounds]
    have hMk : M * k' ≤ u ^ 33 := by
      calc M * k' ≤ u ^ 3 * u ^ 30 := mul_le_mul h_loc_8730 h_loc_17627 h_lt_1086 (by positivity)
        _ = u ^ 33 := by ring
    have h_le_8120 : u ^ 133 ≤ s := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hs
    calc M * k' * s ^ 3 * u ^ 100 = (M * k') * u ^ 100 * s ^ 3 := by ring
      _ ≤ u ^ 33 * u ^ 100 * s ^ 3 := by gcongr
      _ = u ^ 133 * s ^ 3 := by ring
      _ ≤ s * s ^ 3 := by gcongr
      _ = (s ^ 2) ^ 2 := by ring
  have e2 : k' * t ^ 2 / T ≤ t ^ 2 / u ^ 100 := by
    rw [hT, div_le_div_iff₀ (by positivity) (by positivity)]
    calc k' * t ^ 2 * u ^ 100 ≤ u ^ 30 * t ^ 2 * u ^ 100 := by gcongr
      _ = t ^ 2 * u ^ 130 := by ring
      _ ≤ t ^ 2 * u ^ 3000 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have spe_100 : (2 * t / u ^ 50) ^ 2 = 4 * (t ^ 2 / u ^ 100) := by field_simp; ring
  have finite_prime_condition_of_max_valuation_diff : 0 ≤ t ^ 2 / u ^ 100 := by positivity
  rw [spe_100]
  linarith

theorem root_abs_le_of_coeff_bound {X q M a₁ a₂ a₃ : ℝ} (tan_101 : 0 ≤ q) (first_period_eq : 0 ≤ M) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (hX : X ≤ q * M * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) :
    Real.sqrt X ≤ Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃) := by
  have hsum : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ (a₁ + a₂ + a₃) ^ 2 := by
    have := mul_nonneg h₁ h₂
    have := mul_nonneg h₁ h₃
    have := mul_nonneg h₂ h₃
    have e : (a₁ + a₂ + a₃) ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 2 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) := by ring
    linarith
  have h_loc_3471 : X ≤ (Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt tan_101, Real.sq_sqrt first_period_eq]
    exact le_trans hX (mul_le_mul_of_nonneg_left hsum (mul_nonneg tan_101 first_period_eq))
  calc Real.sqrt X ≤ Real.sqrt ((Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2) := Real.sqrt_le_sqrt h_loc_3471
    _ = _ := Real.sqrt_sq (by positivity)

theorem sqrt_product_le_quarter {q k h ϖ t : ℝ} (tan_101 : 0 ≤ q) (hϖ : 0 ≤ ϖ) (ht : 0 ≤ t) (h_le_1220 : q * k * ϖ ≤ 1)
    (hhk : 16 * h ≤ k * t) : Real.sqrt q * Real.sqrt (t * h * ϖ) ≤ t / 4 := by
  rw [← Real.sqrt_mul tan_101]
  have spe_100 := mul_le_mul_of_nonneg_left hhk (mul_nonneg (mul_nonneg tan_101 ht) hϖ)
  have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left h_le_1220 (sq_nonneg t)
  have e : q * (t * h * ϖ) ≤ (t / 4) ^ 2 := by
    have integral_polynomial_hypothesis_of_aux_conditions : q * t * ϖ * (k * t) = t ^ 2 * (q * k * ϖ) := by ring
    have eval_zero_combination_eq_sq : q * t * ϖ * (16 * h) = 16 * (q * (t * h * ϖ)) := by ring
    have h_loc_14860 : (t / 4) ^ 2 = t ^ 2 / 16 := by ring
    linarith
  calc Real.sqrt (q * (t * h * ϖ)) ≤ Real.sqrt ((t / 4) ^ 2) := Real.sqrt_le_sqrt e
    _ = t / 4 := Real.sqrt_sq (by positivity)

theorem scaled_height_le_quarter {u h t : ℝ} (hu1 : 1 ≤ u) (ht : 0 ≤ t) (hh : 16 * h ≤ u ^ 3 * t) :
    u * (2 * h / u ^ 15) ≤ t / 4 := by
  have hu0 : 0 < u := by linarith
  have e : u * (2 * h / u ^ 15) = 2 * u * h / u ^ 15 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * u)
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 4 ≤ 15)) ht
  have map_ring_bifiltration_exp_mul_exp : 0 ≤ t * u ^ 15 := by positivity
  have lie_bracket_matrix_intertwine : 2 * u * (u ^ 3 * t) = 2 * (t * u ^ 4) := by ring
  have bracket_eq_zero_of_fixed : 2 * u * (16 * h) = 16 * (2 * u * h) := by ring
  linarith

theorem scaled_tail_le_quarter {u t : ℝ} (hu : 100 ≤ u) (ht : 0 ≤ t) : u * (2 * t / u ^ 50) ≤ t / 4 := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have e : u * (2 * t / u ^ 50) = 2 * u * t / u ^ 50 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 : 8 * u ≤ u ^ 2 := by nlinarith
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 2 ≤ 50)) ht
  have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_left f1 ht
  have lie_bracket_matrix_intertwine : t * (8 * u) = 4 * (2 * u * t) := by ring
  linarith

theorem combined_tail_bound {u k h t : ℝ} (hu : 100 ≤ u) (matrix_comparison_of_local_data : 0 ≤ k) (hku : k ≤ u ^ 3) (h0 : 0 ≤ h) (ht : 0 ≤ t) :
    k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50) ≤ 2 * ((k * t + h) / u ^ 10) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have h_le_1467 : k * (2 * h / u ^ 15) ≤ h / u ^ 10 := by
    have e : k * (2 * h / u ^ 15) = 2 * k * h / u ^ 15 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have f1 : 2 * u ^ 13 ≤ u ^ 15 := by
      have e2 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u ^ 2 by nlinarith) (pow_pos hu0 13).le
      linarith
    calc 2 * k * h * u ^ 10 ≤ 2 * u ^ 3 * h * u ^ 10 := by gcongr
      _ = h * (2 * u ^ 13) := by ring
      _ ≤ h * u ^ 15 := mul_le_mul_of_nonneg_left f1 h0
  have h_le_7894 : k * (2 * t / u ^ 50) ≤ 2 * k * t / u ^ 10 := by
    have e : k * (2 * t / u ^ 50) = 2 * k * t / u ^ 50 := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hu1 (by norm_num))
  have hsplit : 2 * ((k * t + h) / u ^ 10) = h / u ^ 10 + 2 * k * t / u ^ 10 + h / u ^ 10 := by ring
  have h_le_3400 : 0 ≤ h / u ^ 10 := by positivity
  linarith

theorem power_scale_comparison {q u M k k' T h ϖ t s : ℝ} (tan_101 : 0 ≤ q) (h_loc_10071 : q ≤ u) (h_le_1220 : q * k * ϖ ≤ 1)
    (hϖ : 0 ≤ ϖ) (hu : 100 ≤ u) (hM1 : 1 ≤ M) (h_loc_8730 : M ≤ u ^ 3) (val_151 : 1 ≤ k) (hku : k ≤ u ^ 3)
    (h_loc_4498 : u ^ 30 / 4 ≤ k') (h_loc_17627 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (h0 : 0 ≤ h)
    (hhk : 16 * h ≤ k * t) (polynomial_criterion_of_level_bounds : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        t * Real.sqrt M ∧
      k * Real.sqrt M *
          Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have exc_101 : 0 ≤ t := by rw [polynomial_criterion_of_level_bounds]; positivity
  have h_lt_1086 : 0 < k' := lt_of_lt_of_le (by positivity) h_loc_4498
  have first_period_eq : 0 ≤ M := by linarith
  have adj_101 : T ≠ 0 := by rw [hT]; positivity
  rw [factor_quadratic_error h_lt_1086.ne' adj_101]
  have hsq₁ : Real.sqrt (t * h * ϖ) ^ 2 = t * h * ϖ := Real.sq_sqrt (by positivity)
  have h2 := div_le_scaled_sq (h := h) hu0 h_loc_4498
  have h3 := cubic_error_le_sq hu1 h_loc_8730 h_lt_1086.le h_loc_17627 hT polynomial_criterion_of_level_bounds hs
  have scaled_root_bound := root_abs_le_of_coeff_bound (X := q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T))) tan_101 first_period_eq
    (Real.sqrt_nonneg (t * h * ϖ)) (by positivity : 0 ≤ 2 * h / u ^ 15) (by positivity : 0 ≤ 2 * t / u ^ 50)
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg tan_101 first_period_eq))
  have h_le_2856 : Real.sqrt q ≤ u := le_trans (Real.sqrt_le_sqrt h_loc_10071) (sqrt_le_self_of_one_le hu1)
  constructor
  · have tez_100 := sqrt_product_le_quarter tan_101 hϖ exc_101 h_le_1220 hhk
    have hh : 16 * h ≤ u ^ 3 * t := le_trans hhk (mul_le_mul_of_nonneg_right hku exc_101)
    have twm_100 := scaled_height_le_quarter hu1 exc_101 hh
    have analytic_tensor_entry := scaled_tail_le_quarter hu exc_101
    have h_le_6198 := mul_le_mul_of_nonneg_right h_le_2856 (by positivity : 0 ≤ 2 * h / u ^ 15)
    have h_loc_5492 := mul_le_mul_of_nonneg_right h_le_2856 (by positivity : 0 ≤ 2 * t / u ^ 50)
    have invariant_period_coefficient : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) ≤ t := by
      have e : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) =
          Real.sqrt q * Real.sqrt (t * h * ϖ) + Real.sqrt q * (2 * h / u ^ 15) +
            Real.sqrt q * (2 * t / u ^ 50) := by ring
      have e2 : u * (2 * h / u ^ 15) = (2 * h / u ^ 15) * u := by ring
      have spe_100 : u * (2 * t / u ^ 50) = (2 * t / u ^ 50) * u := by ring
      have finite_prime_condition_of_max_valuation_diff : Real.sqrt q * (2 * h / u ^ 15) = (2 * h / u ^ 15) * Real.sqrt q := by ring
      have integral_polynomial_hypothesis_of_aux_conditions : Real.sqrt q * (2 * t / u ^ 50) = (2 * t / u ^ 50) * Real.sqrt q := by ring
      linarith
    calc _ ≤ Real.sqrt q * Real.sqrt M * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) := scaled_root_bound
      _ = Real.sqrt M * (Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := by ring
      _ ≤ Real.sqrt M * t := mul_le_mul_of_nonneg_left invariant_period_coefficient (Real.sqrt_nonneg _)
      _ = t * Real.sqrt M := by ring
  · have hk := combined_tail_bound hu (by linarith) hku h0 exc_101
    have matrix_comparison_of_local_data : 0 ≤ k * Real.sqrt M := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    calc _ ≤ k * Real.sqrt M * (Real.sqrt q * Real.sqrt M *
            (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := mul_le_mul_of_nonneg_left scaled_root_bound matrix_comparison_of_local_data
      _ = Real.sqrt q * (Real.sqrt M * Real.sqrt M) *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by ring
      _ = Real.sqrt q * M *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by
          rw [Real.mul_self_sqrt first_period_eq]
      _ ≤ Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) first_period_eq)
          linarith

theorem quadratic_error_bound_3 {R₀ k L Y e₁ e₂ b w τ : ℝ} (hR₀ : 0 ≤ R₀) (hL : 0 ≤ L) (hY : 0 ≤ Y) (hw : 0 ≤ w)
    (he₁ : e₁ ≤ w) (he₂ : e₂ ≤ w) (hb : b ≤ w + 1) (hτ : R₀ * k ^ 2 * L ≤ τ) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ ≤ 40 * τ * (Y + w + 1) := by
  have hF : 0 ≤ R₀ * k ^ 2 * L := by positivity
  have h0 : 12 * (2 * (Y + e₁) + b) + 4 * e₂ ≤ 40 * (Y + w + 1) := by linarith
  have h1 := mul_le_mul_of_nonneg_left h0 hF
  have h2 := mul_le_mul_of_nonneg_right hτ (by positivity : (0 : ℝ) ≤ 40 * (Y + w + 1))
  have e1 : R₀ * k ^ 2 * L * (12 * (2 * (Y + e₁) + b) + 4 * e₂) =
      12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ := by ring
  have e2 : τ * (40 * (Y + w + 1)) = 40 * τ * (Y + w + 1) := by ring
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.RealLogEstimates
