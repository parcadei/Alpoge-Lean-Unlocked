module

public import P.WeightedNormMulLe_M04716

@[expose] public section

namespace ExtendedRiemannHypothesis_1

theorem sub_one_le_exp_mul {x r : ℝ} (hx : 0 ≤ x) (h : x * |r| ≤ 1) :
    r - 1 ≤ Real.exp (-x) * r := by
  rcases le_or_gt 0 r with hr | hr
  · have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg hr] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    linarith
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonpos_right h1 hr.le
    linarith

theorem ennreal_quadratic_bound {κ : ℝ} (hκ : 0 < κ) (A OrthogonalParitySystem : ℝ) (hA : 0 ≤ A) : ∃ family_projection_1 : ℝ, 0 < family_projection_1 ∧
    ∀ (B : ℝ) (Z Z' : ENNReal), Z ≤ ENNReal.ofReal (OrthogonalParitySystem * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (family_projection_1 / 4 * B ^ 2) + 2 * ENNReal.ofReal (family_projection_1 / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  set K := max OrthogonalParitySystem 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  set s := min 1 (κ / (4 * (A + 1) * (2 * √K + 1))) with hs
  have h_lt_710 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have det_eq_weight_two_minor : s * (4 * (A + 1) * (2 * √K + 1)) ≤ κ := by
    have := min_le_right 1 (κ / (4 * (A + 1) * (2 * √K + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨s ^ 2, by positivity, fun B Z Z' int_109 hZ' => ?_⟩
  have submodule_independence : 0 ≤ B ^ 2 := sq_nonneg B
  have h_loc_12931 : Z.toReal ≤ K * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact int_109.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) submodule_independence))
  have h_le_3650 : Z'.toReal ≤ s ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (s ^ 2 * B ^ 2) := by
      have : s ^ 2 * B ^ 2 = 4 * (s ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have h_loc_8269 : 0 ≤ Z'.toReal := ENNReal.toReal_nonneg
  have hsq : √(Z.toReal * Z'.toReal) ≤ √K * s * B ^ 2 := by
    have h1 : Z.toReal * Z'.toReal ≤ (√K * s * B ^ 2) ^ 2 := by
      have : (√K * s * B ^ 2) ^ 2 = (K * B ^ 2) * (s ^ 2 * B ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0]
        ring
      rw [this]
      exact mul_le_mul h_loc_12931 h_le_3650 h_loc_8269 (by positivity)
    calc √(Z.toReal * Z'.toReal) ≤ √((√K * s * B ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * s * B ^ 2 := Real.sqrt_sq (by positivity)
  have h3 : A * (2 * (√K * s) + s ^ 2) ≤ κ / 4 := by
    have h4 : 0 ≤ A * s * (1 - s) := mul_nonneg (mul_nonneg hA h_lt_710.le) (by linarith)
    have h5 : 0 ≤ √K * s := mul_nonneg hsK h_lt_710.le
    have abv_100 : A * (2 * (√K * s) + s ^ 2) ≤ (A + 1) * (s * (2 * √K + 1)) := by nlinarith
    linarith
  calc A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤
        A * (2 * (√K * s * B ^ 2) + s ^ 2 * B ^ 2) := by gcongr
    _ = A * (2 * (√K * s) + s ^ 2) * B ^ 2 := by ring
    _ ≤ κ / 4 * B ^ 2 := mul_le_mul_of_nonneg_right h3 submodule_independence

theorem integral_cutoff_bounds {κ : ℝ} (hκ : 0 < κ) (OrthogonalParitySystem A C1 CartierOperator : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ adjoint_relation_of_local_coordinates : ℝ, 1 ≤ adjoint_relation_of_local_coordinates ∧ ∀ T : ℝ, adjoint_relation_of_local_coordinates ≤ T → 1 ≤ 2 * ε * T ∧
      1 + 1 / (2 * Real.pi) * OrthogonalParitySystem * (integral_cutoff (2 * ε * T) T + 2 * ε * T) +
          A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) +
            (1 + |C1|) * (2 * ε * T)) + CartierOperator * (2 * ε * T) <
        1 / (2 * Real.pi) * (3 / 4 * κ) * integral_cutoff (2 * ε * T) T ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k := c * (3 / 4 * κ) with hk
  have matrix_comparison_of_local_data : 0 < k := by positivity
  set h_loc_19327 := (|A| * |C1| + 3) / k + 3 with h_lt_325
  have h_le_5571 : 3 ≤ h_loc_19327 := by
    have : 0 ≤ (|A| * |C1| + 3) / k := by positivity
    linarith
  have h_le_3510 : |A| * |C1| * h_loc_19327 + 3 ≤ k * h_loc_19327 ^ 2 := by
    have h1 : |A| * |C1| + 3 ≤ k * h_loc_19327 := by
      rw [h_lt_325, mul_add, mul_div_cancel₀ _ matrix_comparison_of_local_data.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h_loc_19327)
    nlinarith
  have h_le_5264 : 5 < Real.exp h_loc_19327 := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ h_loc_19327 by linarith)
    nlinarith
  have eva_108 : Real.exp h_loc_19327 - 1 ≠ 0 := by linarith
  set ε := 1 / (2 * (Real.exp h_loc_19327 - 1)) with hε
  have h_lt_1201 : 0 < ε := by
    have : 0 < Real.exp h_loc_19327 - 1 := by linarith
    positivity
  have h_loc_5674 : ε < 1 / 8 := by
    rw [hε, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1 : 1 + 1 / (2 * ε) = Real.exp h_loc_19327 := by
    rw [hε]
    field_simp
    ring
  have hL : Real.log (1 + 1 / (2 * ε)) = h_loc_19327 := by rw [he1, Real.log_exp]
  set δ := 1 / ((|A| + 1) * Real.exp h_loc_19327) with hδ
  have h_lt_109 : 0 < δ := by positivity
  set M := |c * OrthogonalParitySystem| * (h_loc_19327 + 1) + |A| * (1 + |C1|) + |CartierOperator| with hM
  have first_period_eq : 0 ≤ M := by positivity
  refine ⟨ε, h_lt_1201, h_loc_5674, δ, h_lt_109, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have h_loc_18580 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hu0 : M + 1 ≤ 2 * ε * T := by
    have h := le_trans (le_max_right _ _) hT
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨by linarith, ?_⟩
  set u0 := 2 * ε * T with h_arg_1210
  have h_loc_23 : T / u0 = 1 / (2 * ε) := by
    rw [h_arg_1210]
    field_simp
  have hB : integral_cutoff u0 T = u0 * h_loc_19327 := by
    unfold integral_cutoff
    rw [h_loc_23, hL]
  rw [hB, hL, he1]
  have h_loc_20071 : 1 ≤ u0 := by linarith
  have hde : δ * Real.exp h_loc_19327 = 1 / (|A| + 1) := by
    rw [hδ]
    field_simp
  have h_loc_21446 : A * (u0 ^ 2 * (δ * Real.exp h_loc_19327)) ≤ u0 ^ 2 := by
    rw [hde, show A * (u0 ^ 2 * (1 / (|A| + 1))) = u0 ^ 2 * (A / (|A| + 1)) by ring]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [div_le_one (by positivity)]
    linarith [le_abs_self A]
  have hA1 : c * OrthogonalParitySystem * (u0 * h_loc_19327 + u0) ≤ |c * OrthogonalParitySystem| * ((h_loc_19327 + 1) * u0) := by
    rw [show c * OrthogonalParitySystem * (u0 * h_loc_19327 + u0) = c * OrthogonalParitySystem * ((h_loc_19327 + 1) * u0) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA2 : A * (u0 ^ 2 * (|C1| * h_loc_19327)) ≤ |A| * (u0 ^ 2 * (|C1| * h_loc_19327)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have complex_derivative_eq : A * ((1 + |C1|) * u0) ≤ |A| * ((1 + |C1|) * u0) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have matrix_differential_eq : CartierOperator * u0 ≤ |CartierOperator| * u0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have valuation_condition_of_analytic_hypotheses : (|A| * |C1| * h_loc_19327 + 3) * u0 ^ 2 ≤ k * (u0 * h_loc_19327) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_3510 (sq_nonneg u0)
    nlinarith
  have hq : 1 + M * u0 < 2 * u0 ^ 2 := by
    have h5 : (M + 1) * u0 ≤ u0 * u0 := mul_le_mul_of_nonneg_right hu0 (by linarith)
    have abv_100 : 1 ≤ u0 * u0 := one_le_mul_of_one_le_of_one_le h_loc_20071 h_loc_20071
    linarith
  linarith

end ExtendedRiemannHypothesis_1
