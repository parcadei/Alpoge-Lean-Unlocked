module
public import P.TransferOfSurjectiveReindexing_M16584

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1.IntegerSeparation

theorem one_le_and_le_sixth_power {M s : ℝ} (hM : 0 ≤ M) (hs : 1 + M ≤ s) : 1 ≤ s ∧ M ≤ s ^ 6 := by
  have hs1 : 1 ≤ s := by linarith
  refine ⟨hs1, ?_⟩
  calc M ≤ s := by linarith
    _ = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)

theorem eval_bivariate_weight_add (γ : ℕ → ℕ → ℝ) (r u v : ℝ) :
    bivariate_series_value (bivariate_weight_1 r + γ) u v = u ^ 3 * v - r * v ^ 3 + bivariate_series_value γ u v := by
  rw [bivariate_series_add, eval_bivariate_weight]

theorem bivariate_vertical_expansion {γ : ℕ → ℕ → ℝ} (hγ : iterated_polynomial_condition_1 γ 48) (u v b : ℝ) :
    bivariate_series_value γ u (v + b) =
      bivariate_series_value γ u v + transform_polynomial_atlas γ 0 1 u v * b + transform_polynomial_atlas γ 0 2 u v * b ^ 2 := by
  have h_loc_5483 : transform_polynomial_atlas γ 0 3 u v = 0 := transform_zero_of_weight_lt hγ (by norm_num) u v
  have h := bivariate_taylor_expansion γ u v 0 b
  rw [add_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, h_loc_5483, transform_zero_zero]

theorem exists_local_series_bound {γ : ℕ → ℕ → ℝ} (hγ : iterated_polynomial_condition_1 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ K₂ s₁ : ℝ, 1 ≤ K₂ ∧ 1 ≤ s₁ ∧ ∀ s u₀ v₀ u₁ v₁ : ℝ, s₁ ≤ s → admissible_real_parameters e s u₀ v₀ →
      admissible_real_parameters e s u₁ v₁ → |bivariate_series_value (bivariate_weight_1 r + γ) u₀ v₀| ≤ s ^ 27 →
      |bivariate_series_value (bivariate_weight_1 r + γ) u₁ v₁| ≤ s ^ 27 → 1 ≤ |u₁ - u₀| →
        |u₁ - u₀| ≤ s ^ 12 → |v₁ - v₀| ≤ K₂ * |u₁ - u₀| * s ^ 6 := by
  obtain ⟨K₁, hK₁⟩ := cubic_error_of_series_bound hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hH : iterated_polynomial_condition_1 (bivariate_weight_1 r + γ) 54 := (bivariate_weight_ideal_condition r).add (hγ.mono (by norm_num))
  have hcb : 0 ≤ homogeneous_coefficient_bound γ := by
    unfold homogeneous_coefficient_bound
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 20 * homogeneous_coefficient_bound (bivariate_weight_1 r + γ) * K ^ 7 := ⟨_, rfl⟩
  have analytic_geometry : 0 ≤ C := by
    have : 0 ≤ homogeneous_coefficient_bound (bivariate_weight_1 r + γ) := by
      unfold homogeneous_coefficient_bound
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (2 * |K₁| + homogeneous_coefficient_bound γ * K ^ 7 + homogeneous_coefficient_bound γ * K ^ 7 * (2 * K)) / (e ^ 3 / 2) :=
    ⟨_, rfl⟩
  have h_loc_4200 : 0 < e ^ 3 / 2 := by positivity
  have first_period_eq : 0 ≤ M := by rw [hM]; positivity
  have h_le_2281 : M * (e ^ 3 / 2) =
      2 * |K₁| + homogeneous_coefficient_bound γ * K ^ 7 + homogeneous_coefficient_bound γ * K ^ 7 * (2 * K) := by
    rw [hM]; field_simp
  refine ⟨1 + 2 * (2 + C) / e ^ 3, 1 + M, ?_, by linarith, ?_⟩
  · have : 0 ≤ 2 * (2 + C) / e ^ 3 := by positivity
    linarith
  intro s u₀ v₀ u₁ v₁ hs hb₀ hb₁ h_loc_107 hH₁ harnack_imaginary_part ha
  obtain ⟨hs1, h_lt_1280⟩ := one_le_and_le_sixth_power first_period_eq hs
  obtain ⟨h_mem_1062, hv₀⟩ := admissible_real_parameters.abs_coeff_le_norm_sum he hs1 hb₀
  obtain ⟨hu₁, hv₁⟩ := admissible_real_parameters.abs_coeff_le_norm_sum he hs1 hb₁
  rw [← hK] at h_mem_1062 hv₀ hu₁ hv₁
  have hφ₀ := hK₁ s u₀ v₀ hs1 hb₀ h_loc_107
  have hφ₁ := hK₁ s u₁ v₁ hs1 hb₁ hH₁
  obtain ⟨h_arg_1574, -, h_arg_8275, -⟩ := id hb₀
  obtain ⟨-, -, h_arg_14680, -⟩ := id hb₁
  have hs0 : 0 < s := by linarith
  have h_lt_131 : 0 < v₀ := lt_of_lt_of_le (by positivity) h_arg_8275
  have h_lt_295 : 0 < v₁ := lt_of_lt_of_le (by positivity) h_arg_14680
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u₁ ^ 3 - r * (v₁ ^ 2 + v₁ * v₀ + v₀ ^ 2) +
      transform_polynomial_atlas γ 0 1 u₁ v₀ + transform_polynomial_atlas γ 0 2 u₁ v₀ * (v₁ - v₀) := ⟨_, rfl⟩
  have exists_square_parameter_configuration : bivariate_series_value (bivariate_weight_1 r + γ) u₁ v₁ - bivariate_series_value (bivariate_weight_1 r + γ) u₁ v₀ =
      (v₁ - v₀) * Q := by
    have h := bivariate_vertical_expansion hγ u₁ v₀ (v₁ - v₀)
    have e1 : v₀ + (v₁ - v₀) = v₁ := by ring
    rw [e1] at h
    rw [eval_bivariate_weight_add, eval_bivariate_weight_add, h, hQ]
    ring
  have h_le_1391 : |transform_polynomial_atlas γ 0 1 u₁ v₀| ≤ homogeneous_coefficient_bound γ * K ^ 7 * s ^ 30 := by
    simpa using abs_transform_polynomial_atlas_le hγ 0 1 hK1 hs1 hu₁ hv₀
  have h_le_751 : |transform_polynomial_atlas γ 0 2 u₁ v₀| ≤ homogeneous_coefficient_bound γ * K ^ 7 * s ^ 12 := by
    simpa using abs_transform_polynomial_atlas_le hγ 0 2 hK1 hs1 hu₁ hv₀
  have hb : |v₁ - v₀| ≤ 2 * K * s ^ 18 := by
    have h0 := abs_le.mp hv₀
    have h1 := abs_le.mp hv₁
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have height_bound_prod : transform_polynomial_atlas γ 0 2 u₁ v₀ * (v₁ - v₀) ≤
      homogeneous_coefficient_bound γ * K ^ 7 * s ^ 12 * (2 * K * s ^ 18) := by
    calc _ ≤ |transform_polynomial_atlas γ 0 2 u₁ v₀ * (v₁ - v₀)| := le_abs_self _
      _ = |transform_polynomial_atlas γ 0 2 u₁ v₀| * |v₁ - v₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul h_le_751 hb (abs_nonneg _) (by positivity)
  have hu3 : e ^ 3 * s ^ 36 ≤ u₀ ^ 3 := by
    have h0 : 0 ≤ e * s ^ 12 := by positivity
    calc e ^ 3 * s ^ 36 = (e * s ^ 12) ^ 3 := by ring
      _ ≤ u₀ ^ 3 := pow_le_pow_left₀ h0 h_arg_1574 3
  have h_loc_23247 : 0 ≤ r * (v₁ * v₀) := by positivity
  have h_le_2507 : (2 * |K₁| + homogeneous_coefficient_bound γ * K ^ 7 + homogeneous_coefficient_bound γ * K ^ 7 * (2 * K)) * s ^ 30 ≤
      e ^ 3 / 2 * s ^ 36 := by
    rw [← h_le_2281]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (e ^ 3 / 2) * s ^ 30 = e ^ 3 / 2 * (M * s ^ 30) := by ring
      _ ≤ e ^ 3 / 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = e ^ 3 / 2 * s ^ 36 := by ring
  have h_le_1433 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h_mem_608 : Q ≤ -(e ^ 3 / 2 * s ^ 36) := by
    have a0 := le_abs_self (u₀ ^ 3 - r * v₀ ^ 2)
    have a1 := le_abs_self (u₁ ^ 3 - r * v₁ ^ 2)
    have a2 := le_abs_self (transform_polynomial_atlas γ 0 1 u₁ v₀)
    rw [hQ]
    linarith
  have h_le_4374 : e ^ 3 / 2 * s ^ 36 ≤ |Q| := by
    have := neg_le_abs Q
    linarith
  have hT := weighted_polynomial_estimate_1 (N := 1) (L := 1) (m := 0) hH (by norm_num) hK1 le_rfl hs1
    h_mem_1062 hv₀ (by rw [abs_zero]; positivity) ha
  have e1 : u₀ + (u₁ - u₀) = u₁ := by ring
  have e2 : v₀ + 0 * (u₁ - u₀) = v₀ := by ring
  rw [e1, e2, series_at_unit_scale] at hT
  have hT' : |bivariate_series_value (bivariate_weight_1 r + γ) u₁ v₀ - bivariate_series_value (bivariate_weight_1 r + γ) u₀ v₀| ≤
      C * |u₁ - u₀| * s ^ 42 := by
    refine hT.trans (le_of_eq ?_)
    rw [hC]
    norm_num
  have h_loc_8971 : s ^ 27 ≤ |u₁ - u₀| * s ^ 42 := by
    calc s ^ 27 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
      _ ≤ |u₁ - u₀| * s ^ 42 := le_mul_of_one_le_left (by positivity) harnack_imaginary_part
  have h_loc_24222 : |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by
    have hdiff : |(v₁ - v₀) * Q| ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := by
      rw [← exists_square_parameter_configuration, abs_le]
      have p1 := abs_le.mp hH₁
      have p0 := abs_le.mp h_loc_107
      have matrix_tuple_value := abs_le.mp hT'
      constructor <;> linarith [p1.1, p1.2, p0.1, p0.2, matrix_tuple_value.1, matrix_tuple_value.2]
    rw [abs_mul] at hdiff
    calc |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ |v₁ - v₀| * |Q| :=
          mul_le_mul_of_nonneg_left h_le_4374 (abs_nonneg _)
      _ ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := hdiff
      _ ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by linarith
  have hY : 0 < e ^ 3 / 2 * s ^ 36 := by positivity
  have hb' : |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := by
    rw [← le_div_iff₀ hY] at h_loc_24222
    refine h_loc_24222.trans (le_of_eq ?_)
    field_simp
  calc |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := hb'
    _ ≤ (1 + 2 * (2 + C) / e ^ 3) * |u₁ - u₀| * s ^ 6 := by gcongr; linarith

theorem first_derivative_lower_bound {γ : ℕ → ℕ → ℝ} (hγ : iterated_polynomial_condition_1 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ s₃ : ℝ, 1 ≤ s₃ ∧ ∀ s u v : ℝ, s₃ ≤ s → admissible_real_parameters e s u v →
      |bivariate_series_value (bivariate_weight_1 r + γ) u v| ≤ s ^ 27 →
      r * e ^ 2 * s ^ 36 ≤ |transform_polynomial_atlas (bivariate_weight_1 r + γ) 0 1 u v| := by
  obtain ⟨K₁, hK₁⟩ := cubic_error_of_series_bound hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hcb : 0 ≤ homogeneous_coefficient_bound γ := by
    unfold homogeneous_coefficient_bound
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|K₁| + homogeneous_coefficient_bound γ * K ^ 7) / (r * e ^ 2) := ⟨_, rfl⟩
  have twisted_real_part_cosine_bound : 0 < r * e ^ 2 := by positivity
  have first_period_eq : 0 ≤ M := by rw [hM]; positivity
  have h_loc_15690 : M * (r * e ^ 2) = |K₁| + homogeneous_coefficient_bound γ * K ^ 7 := by
    rw [hM]; field_simp
  refine ⟨1 + M, by linarith, fun s u v hs height_bound_scaled_monomial com_102 => ?_⟩
  obtain ⟨hs1, h_lt_1280⟩ := one_le_and_le_sixth_power first_period_eq hs
  obtain ⟨hu, wed_100⟩ := admissible_real_parameters.abs_coeff_le_norm_sum he hs1 height_bound_scaled_monomial
  rw [← hK] at hu wed_100
  have hφ := hK₁ s u v hs1 height_bound_scaled_monomial com_102
  obtain ⟨-, -, height_cons_one_le_sum, -⟩ := id height_bound_scaled_monomial
  have htc : |transform_polynomial_atlas γ 0 1 u v| ≤ homogeneous_coefficient_bound γ * K ^ 7 * s ^ 30 := by
    simpa using abs_transform_polynomial_atlas_le hγ 0 1 hK1 hs1 hu wed_100
  have polynomial_span_condition_holds : e ^ 2 * s ^ 36 ≤ v ^ 2 := by
    have h0 : 0 ≤ e * s ^ 18 := by positivity
    calc e ^ 2 * s ^ 36 = (e * s ^ 18) ^ 2 := by ring
      _ ≤ v ^ 2 := pow_le_pow_left₀ h0 height_cons_one_le_sum 2
  have hlo_102 : (|K₁| + homogeneous_coefficient_bound γ * K ^ 7) * s ^ 30 ≤ r * e ^ 2 * s ^ 36 := by
    rw [← h_loc_15690]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (r * e ^ 2) * s ^ 30 = r * e ^ 2 * (M * s ^ 30) := by ring
      _ ≤ r * e ^ 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = r * e ^ 2 * s ^ 36 := by ring
  have h_le_1433 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h3 : r * (e ^ 2 * s ^ 36) ≤ r * v ^ 2 := mul_le_mul_of_nonneg_left polynomial_span_condition_holds hr.le
  have heq : transform_polynomial_atlas (bivariate_weight_1 r + γ) 0 1 u v =
      (u ^ 3 - r * v ^ 2) - 2 * r * v ^ 2 + transform_polynomial_atlas γ 0 1 u v := by
    rw [transform_coefficient_add, vertical_coefficient_bivariate_weight]
    ring
  rw [heq]
  refine le_trans ?_ (neg_le_abs _)
  have h1 := le_abs_self (u ^ 3 - r * v ^ 2)
  have h2 := le_abs_self (transform_polynomial_atlas γ 0 1 u v)
  linarith

end w_arith.Deduction_1.BinaryValues_1.IntegerSeparation
