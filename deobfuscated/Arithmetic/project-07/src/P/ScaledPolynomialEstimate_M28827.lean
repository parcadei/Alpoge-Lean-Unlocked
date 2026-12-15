module
public import P.TransferOfSurjectiveReindexing_M16584

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1.IntegerSeparation


theorem scaled_polynomial_estimate_1 {r e M s u v m w φ ε₁ ε₂ a b c : ℝ} (hr : 0 < r) (he : 0 < e)
    (hM : 1 ≤ M) (hrM : r ≤ M) (hs : 1 ≤ s) (hu : e * s ^ 12 ≤ u) (wed_100 : e * s ^ 18 ≤ v)
    (hu' : |u| ≤ M * s ^ 12) (hv' : |v| ≤ M * s ^ 18) (hφ : |φ| ≤ M * s ^ 30)
    (h₂ : |ε₂| ≤ M * s ^ 30) (h₁ : |ε₁| ≤ M * s ^ 36) (hw : |w| ≤ M * s ^ 36)
    (hmw : |m * w| ≤ M * s ^ 42) (ha : |a| ≤ M * s ^ 24) (hb : |b| ≤ M * s ^ 18)
    (hc : |c| ≤ M * s ^ 12) (h_loc_7355 : r * v ^ 2 = u ^ 3 - φ) (hwe : w = 2 * r * v ^ 2 + ε₂)
    (h_loc_20116 : m * w = 3 * u ^ 2 * v + ε₁) (h_loc_16619 : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6) :
    2 * r * e ^ 7 / M ^ 2 * s ^ 30 ≤
      |3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2| := by
  have first_period_eq : 0 < M := by linarith
  have hs0 : 0 < s := by linarith
  have h_le_5598 : M ^ 4 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have hM3 : M ^ 3 ≤ M ^ 6 := pow_le_pow_right₀ hM (by norm_num)
  have h_le_151 : s ^ 90 ≤ s ^ 96 := pow_le_pow_right₀ hs (by norm_num)
  have hd : |ε₂ - φ| ≤ 2 * M * s ^ 30 := by
    calc |ε₂ - φ| ≤ |ε₂| + |φ| := abs_sub _ _
      _ ≤ M * s ^ 30 + M * s ^ 30 := add_le_add h₂ hφ
      _ = 2 * M * s ^ 30 := by ring
  have pol_110 : |12 * r * u * v ^ 3 * (ε₂ - φ)| ≤ 24 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| * |v| ^ 3 * |ε₂ - φ|
        ≤ 12 * M * (M * s ^ 12) * (M * s ^ 18) ^ 3 * (2 * M * s ^ 30) := by gcongr
      _ = 24 * M ^ 6 * s ^ 96 := by ring
  have polynomial_relation_iff : |3 * u * v * ε₂ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| * |v| * |ε₂| ^ 2 ≤ 3 * (M * s ^ 12) * (M * s ^ 18) * (M * s ^ 30) ^ 2 := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have combined_bound_eq : |9 * u ^ 4 * v * ε₂| ≤ 9 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 9 * |u| ^ 4 * |v| * |ε₂| ≤ 9 * (M * s ^ 12) ^ 4 * (M * s ^ 18) * (M * s ^ 30) := by
          gcongr
      _ = 9 * M ^ 6 * s ^ 96 := by ring
  have integral_base_eq : |12 * r * u ^ 2 * v ^ 2 * ε₁| ≤ 12 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 12 * r * |u| ^ 2 * |v| ^ 2 * |ε₁|
        ≤ 12 * M * (M * s ^ 12) ^ 2 * (M * s ^ 18) ^ 2 * (M * s ^ 36) := by gcongr
      _ = 12 * M ^ 6 * s ^ 96 := by ring
  have continuous_matrix_eq_2 : |3 * u ^ 2 * ε₁ * ε₂| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc 3 * |u| ^ 2 * |ε₁| * |ε₂| ≤ 3 * (M * s ^ 12) ^ 2 * (M * s ^ 36) * (M * s ^ 30) := by
          gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have matrix_submodule_eq : |3 * r * v * ε₁ ^ 2| ≤ 3 * M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow, abs_of_pos hr, Nat.abs_ofNat]
    calc 3 * r * |v| * |ε₁| ^ 2 ≤ 3 * M * (M * s ^ 18) * (M * s ^ 36) ^ 2 := by gcongr
      _ = 3 * M ^ 4 * s ^ 90 := by ring
      _ ≤ 3 * M ^ 6 * s ^ 96 := by gcongr
  have h_le_1057 : |a * w ^ 2| ≤ M ^ 6 * s ^ 96 := by
    simp only [abs_mul, abs_pow]
    calc |a| * |w| ^ 2 ≤ (M * s ^ 24) * (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have h_loc_20097 : |b * (m * w) * w| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_mul b]
    calc |b| * |m * w| * |w| ≤ (M * s ^ 18) * (M * s ^ 42) * (M * s ^ 36) := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have h_le_889 : |c * (m * w) ^ 2| ≤ M ^ 6 * s ^ 96 := by
    rw [abs_mul, abs_pow]
    calc |c| * |m * w| ^ 2 ≤ (M * s ^ 12) * (M * s ^ 42) ^ 2 := by gcongr
      _ = M ^ 3 * s ^ 96 := by ring
      _ ≤ M ^ 6 * s ^ 96 := by gcongr
  have h_loc_3471 : 3 * r * e ^ 7 * s ^ 102 ≤ 3 * r * u ^ 4 * v ^ 3 := by
    calc 3 * r * e ^ 7 * s ^ 102 = 3 * r * (e * s ^ 12) ^ 4 * (e * s ^ 18) ^ 3 := by ring
      _ ≤ 3 * r * u ^ 4 * v ^ 3 := by gcongr
  have hsum : 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 102 := by
    calc 57 * M ^ 6 * s ^ 96 ≤ r * e ^ 7 * s ^ 6 * s ^ 96 := by gcongr
      _ = r * e ^ 7 * s ^ 102 := by ring
  set p := 3 * u * v + a + (3 * u ^ 2 + b) * m + (-(3 * r * v) + c) * m ^ 2 with hp
  have hsplit : 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 =
      3 * r * u ^ 4 * v ^ 3 + (12 * r * u * v ^ 3 * (ε₂ - φ) + 3 * u * v * ε₂ ^ 2 +
        9 * u ^ 4 * v * ε₂ - 12 * r * u ^ 2 * v ^ 2 * ε₁ + 3 * u ^ 2 * ε₁ * ε₂ -
        3 * r * v * ε₁ ^ 2) := by
    rw [h_loc_20116, hwe]
    linear_combination (12 * r * u * v ^ 3) * h_loc_7355
  have hlo_102 : w ^ 2 * p = 3 * u * v * w ^ 2 + 3 * u ^ 2 * (m * w) * w - 3 * r * v * (m * w) ^ 2 +
      (a * w ^ 2 + b * (m * w) * w + c * (m * w) ^ 2) := by
    rw [hp]; ring
  have hei_109 : 2 * r * e ^ 7 * s ^ 102 ≤ w ^ 2 * p := by
    rw [hlo_102, hsplit]
    linarith [neg_abs_le (12 * r * u * v ^ 3 * (ε₂ - φ)), neg_abs_le (3 * u * v * ε₂ ^ 2),
      neg_abs_le (9 * u ^ 4 * v * ε₂), le_abs_self (12 * r * u ^ 2 * v ^ 2 * ε₁),
      neg_abs_le (3 * u ^ 2 * ε₁ * ε₂), le_abs_self (3 * r * v * ε₁ ^ 2),
      neg_abs_le (a * w ^ 2), neg_abs_le (b * (m * w) * w), neg_abs_le (c * (m * w) ^ 2)]
  have exists_norm_reduction : w ^ 2 ≤ M ^ 2 * s ^ 72 := by
    calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      _ ≤ (M * s ^ 36) ^ 2 := by gcongr
      _ = M ^ 2 * s ^ 72 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < s ^ 72)
  calc s ^ 72 * (2 * r * e ^ 7 * s ^ 30) = 2 * r * e ^ 7 * s ^ 102 := by ring
    _ ≤ w ^ 2 * p := hei_109
    _ ≤ w ^ 2 * |p| := mul_le_mul_of_nonneg_left (le_abs_self p) (sq_nonneg w)
    _ ≤ M ^ 2 * s ^ 72 * |p| := mul_le_mul_of_nonneg_right exists_norm_reduction (abs_nonneg p)
    _ = s ^ 72 * (|p| * M ^ 2) := by ring

theorem directional_derivative_upper_bound {γ : ℕ → ℕ → ℝ} (hγ : iterated_polynomial_condition_1 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ κ s₄ : ℝ, 0 < κ ∧ 1 ≤ s₄ ∧ ∀ s u v m : ℝ, s₄ ≤ s →
      admissible_real_parameters e s u v → |bivariate_series_value (bivariate_weight_1 r + γ) u v| ≤ s ^ 27 →
      |transform_polynomial_atlas (bivariate_weight_1 r + γ) 1 0 u v + transform_polynomial_atlas (bivariate_weight_1 r + γ) 0 1 u v * m| ≤
        s ^ 33 →
      κ * s ^ 30 ≤ |transform_polynomial_atlas (bivariate_weight_1 r + γ) 2 0 u v +
        transform_polynomial_atlas (bivariate_weight_1 r + γ) 1 1 u v * m +
        transform_polynomial_atlas (bivariate_weight_1 r + γ) 0 2 u v * m ^ 2| := by
  obtain ⟨K₁, hK₁⟩ := cubic_error_of_series_bound hγ he r
  have hK : 1 ≤ 1 + 1 / e := by have := one_div_pos.mpr he; linarith
  generalize h_loc_10744 : 1 + 1 / e = K at hK
  have hK0 : 0 ≤ K := by linarith
  have hB : 0 ≤ homogeneous_coefficient_bound γ := by unfold homogeneous_coefficient_bound; positivity
  obtain ⟨C, hC⟩ : ∃ C, homogeneous_coefficient_bound γ * K ^ 7 = C := ⟨_, rfl⟩
  have analytic_geometry : 0 ≤ C := hC ▸ mul_nonneg hB (pow_nonneg hK0 7)
  obtain ⟨M, h_arg_5284⟩ : ∃ M, M = 1 + r + K + |K₁| + C + 2 * r * K ^ 2 + 3 * K ^ 3 := ⟨_, rfl⟩
  have hK2 : 0 ≤ 2 * r * K ^ 2 := by positivity
  have h_loc_1336 : 0 ≤ 3 * K ^ 3 := by positivity
  have habs : 0 ≤ |K₁| := abs_nonneg K₁
  have hM : 1 ≤ M := by linarith
  have h_le_2507 : 0 ≤ 57 * M ^ 6 / (r * e ^ 7) := by positivity
  refine ⟨2 * r * e ^ 7 / M ^ 2, 1 + 57 * M ^ 6 / (r * e ^ 7), by positivity, by linarith, ?_⟩
  intro s u v m hs height_bound_scaled_monomial com_102 hp1
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨hu', hv'⟩ := admissible_real_parameters.abs_coeff_le_norm_sum he hs1 height_bound_scaled_monomial
  rw [h_loc_10744] at hu' hv'
  have h_ne_zero_77 : |transform_polynomial_atlas γ 1 0 u v| ≤ C * s ^ 36 := hC ▸ abs_transform_polynomial_atlas_le hγ 1 0 hK hs1 hu' hv'
  have h_le_8354 : |transform_polynomial_atlas γ 0 1 u v| ≤ C * s ^ 30 := hC ▸ abs_transform_polynomial_atlas_le hγ 0 1 hK hs1 hu' hv'
  have h_le_2700 : |transform_polynomial_atlas γ 2 0 u v| ≤ C * s ^ 24 := hC ▸ abs_transform_polynomial_atlas_le hγ 2 0 hK hs1 hu' hv'
  have h_le_7223 : |transform_polynomial_atlas γ 1 1 u v| ≤ C * s ^ 18 := hC ▸ abs_transform_polynomial_atlas_le hγ 1 1 hK hs1 hu' hv'
  have h_le_4729 : |transform_polynomial_atlas γ 0 2 u v| ≤ C * s ^ 12 := hC ▸ abs_transform_polynomial_atlas_le hγ 0 2 hK hs1 hu' hv'
  simp only [transform_coefficient_add, bivariate_weight_linear_first, vertical_coefficient_bivariate_weight,
    bivariate_weight_quadratic_first, bivariate_weight_mixed_coeff,
    bivariate_weight_quadratic_second] at hp1 ⊢
  generalize transform_polynomial_atlas γ 1 0 u v = h_arg_3915 at h_ne_zero_77 hp1
  generalize transform_polynomial_atlas γ 0 1 u v = h_lt_910 at h_le_8354 hp1
  have h_le_6153 : s ^ 30 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have h_loc_14523 : s ^ 33 ≤ s ^ 36 := pow_le_pow_right₀ hs1 (by norm_num)
  have h_loc_21707 : s ^ 36 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
  have hφ : |u ^ 3 - r * v ^ 2| ≤ |K₁| * s ^ 30 :=
    (hK₁ s u v hs1 height_bound_scaled_monomial com_102).trans (by gcongr; exact le_abs_self K₁)
  have h₂ : |-(u ^ 3 - r * v ^ 2) - h_lt_910| ≤ (|K₁| + C) * s ^ 30 := by
    calc |-(u ^ 3 - r * v ^ 2) - h_lt_910| ≤ |-(u ^ 3 - r * v ^ 2)| + |h_lt_910| := abs_sub _ _
      _ = |u ^ 3 - r * v ^ 2| + |h_lt_910| := by rw [abs_neg]
      _ ≤ |K₁| * s ^ 30 + C * s ^ 30 := add_le_add hφ h_le_8354
      _ = (|K₁| + C) * s ^ 30 := by ring
  have h₂' : |-(u ^ 3 - r * v ^ 2) - h_lt_910| ≤ (|K₁| + C) * s ^ 36 :=
    h₂.trans (mul_le_mul_of_nonneg_left h_le_6153 (by linarith))
  have h₁ : |h_arg_3915 - (3 * u ^ 2 * v + h_arg_3915 + (u ^ 3 - 3 * r * v ^ 2 + h_lt_910) * m)| ≤
      (C + 1) * s ^ 36 := by
    calc _ ≤ |h_arg_3915| + |3 * u ^ 2 * v + h_arg_3915 + (u ^ 3 - 3 * r * v ^ 2 + h_lt_910) * m| := abs_sub _ _
      _ ≤ C * s ^ 36 + s ^ 36 := add_le_add h_ne_zero_77 (hp1.trans h_loc_14523)
      _ = (C + 1) * s ^ 36 := by ring
  have h₁' : |h_arg_3915 - (3 * u ^ 2 * v + h_arg_3915 + (u ^ 3 - 3 * r * v ^ 2 + h_lt_910) * m)| ≤
      (C + 1) * s ^ 42 := h₁.trans (mul_le_mul_of_nonneg_left h_loc_21707 (by linarith))
  have hw : |2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - h_lt_910)| ≤
      (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by
    calc _ ≤ |2 * r * v ^ 2| + |-(u ^ 3 - r * v ^ 2) - h_lt_910| := abs_add_le _ _
      _ = 2 * r * |v| ^ 2 + |-(u ^ 3 - r * v ^ 2) - h_lt_910| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos hr, abs_two]
      _ ≤ 2 * r * (K * s ^ 18) ^ 2 + (|K₁| + C) * s ^ 36 := by gcongr
      _ = (2 * r * K ^ 2 + |K₁| + C) * s ^ 36 := by ring
  have h_loc_20116 : m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - h_lt_910)) =
      3 * u ^ 2 * v + (h_arg_3915 - (3 * u ^ 2 * v + h_arg_3915 + (u ^ 3 - 3 * r * v ^ 2 + h_lt_910) * m)) := by
    ring
  have hmw : |m * (2 * r * v ^ 2 + (-(u ^ 3 - r * v ^ 2) - h_lt_910))| ≤
      (3 * K ^ 3 + C + 1) * s ^ 42 := by
    rw [h_loc_20116]
    calc _ ≤ |3 * u ^ 2 * v| +
          |h_arg_3915 - (3 * u ^ 2 * v + h_arg_3915 + (u ^ 3 - 3 * r * v ^ 2 + h_lt_910) * m)| := abs_add_le _ _
      _ = 3 * |u| ^ 2 * |v| +
          |h_arg_3915 - (3 * u ^ 2 * v + h_arg_3915 + (u ^ 3 - 3 * r * v ^ 2 + h_lt_910) * m)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 3 * (K * s ^ 12) ^ 2 * (K * s ^ 18) + (C + 1) * s ^ 42 := by gcongr
      _ = (3 * K ^ 3 + C + 1) * s ^ 42 := by ring
  have h_loc_16619 : 57 * M ^ 6 ≤ r * e ^ 7 * s ^ 6 := by
    have h_lt_1280 : s ≤ s ^ 6 := le_self_pow₀ hs1 (by norm_num)
    have abv_100 : 57 * M ^ 6 / (r * e ^ 7) ≤ s ^ 6 := by linarith
    rw [div_le_iff₀ (by positivity)] at abv_100
    linarith
  exact scaled_polynomial_estimate_1 hr he hM (by linarith) hs1 height_bound_scaled_monomial.1 height_bound_scaled_monomial.2.2.1
    (hu'.trans (by gcongr; linarith)) (hv'.trans (by gcongr; linarith))
    (hφ.trans (by gcongr; linarith)) (h₂.trans (by gcongr; linarith))
    (h₁.trans (by gcongr; linarith)) (hw.trans (by gcongr; linarith))
    (hmw.trans (by gcongr; linarith)) (h_le_2700.trans (by gcongr; linarith))
    (h_le_7223.trans (by gcongr; linarith)) (h_le_4729.trans (by gcongr; linarith)) (by ring) rfl h_loc_20116 h_loc_16619

end w_arith.Deduction_1.BinaryValues_1.IntegerSeparation
