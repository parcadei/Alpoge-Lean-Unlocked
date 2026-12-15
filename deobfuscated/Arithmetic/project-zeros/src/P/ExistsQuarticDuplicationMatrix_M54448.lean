module
public import P.PowerGrowthEstimateOfLePow_M84578
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

namespace LogEstimate

theorem exists_quartic_duplication_matrix (h T M x N' N'' P Q m e e2 AnalyticPolynomials_1 DedekindArithmetic_10 relation_witness_compatible exists_square_decomposition_of_quartic : ℝ) (hx : 10 ^ 11 ≤ x) (hM1 : 1 ≤ M)
    (hlo_102 : M ^ 2 * x ^ 7 ≤ T) (hh : 0 ≤ h) (hme_102 : relation_witness_compatible ≤ h) (hN' : N' ≤ M) (h_loc_17238 : 0 ≤ N')
    (h_loc_21775 : N'' ≤ M) (h_arg_4929 : 0 ≤ N'') (hP : P ≤ M) (hP0 : 0 ≤ P) (hQ : Q ≤ M) (h_ne_zero_368 : 0 ≤ Q)
    (hm : m ≤ x) (hm0 : 0 ≤ m) (he : e ≤ x) (he0 : 0 ≤ e) (intertwine_transformed_operator : e2 ≤ x) (h_le_8048 : 0 ≤ e2)
    (hl : 0 ≤ exists_square_decomposition_of_quartic) (level_ne_one : exists_square_decomposition_of_quartic ≤ 1) (h_le_6454 : AnalyticPolynomials_1 ≤ 5 * x ^ 5) (h_le_5311 : DedekindArithmetic_10 ≤ 6 * x ^ 6) :
    (N' * (h * P * m * (e * exists_square_decomposition_of_quartic) + h * P * AnalyticPolynomials_1 + relation_witness_compatible) ≤ h * T / 2) ∧
    (h * Q * m * (e2 * exists_square_decomposition_of_quartic) + h * Q * DedekindArithmetic_10 ≤ h * T) ∧
    (N'' * (10 * (h * Q * m * (e2 * exists_square_decomposition_of_quartic) + h * Q * DedekindArithmetic_10 + relation_witness_compatible)) ≤ h * T ^ 2 / 10 ^ 9) := by
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have x0 : (0 : ℝ) ≤ x := le_trans zero_le_one x1
  have M0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  have h_le_4554 : 1 ≤ M * x ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ x1)
  have h_le_2178 : 1 ≤ M ^ 2 * x ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have h_le_7646 : 1 ≤ M ^ 2 * x ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have T1 : 1 ≤ T := h_le_7646.trans hlo_102
  have h_le_8409 : x * x ≤ x ^ 6 := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  have h_le_4251 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
  have h_le_2099 : 0 ≤ h * M := mul_nonneg hh M0
  have h_le_2566 : 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ T := by
    calc 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ x * (M ^ 2 * x ^ 6) :=
          mul_le_mul_of_nonneg_right hx (le_trans zero_le_one h_le_2178)
      _ = M ^ 2 * x ^ 7 := by ring
      _ ≤ T := hlo_102
  have h_ne_zero_699 : 0 ≤ h * (M ^ 2 * x ^ 6) := mul_nonneg hh (le_trans zero_le_one h_le_2178)
  have h_loc_9711 : 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) ≤ h * T := by
    calc 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) = h * (10 ^ 11 * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_le_2566 hh
  have h_loc_5772 : h * (M * x ^ 6) ≤ h * (M ^ 2 * x ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero)
      (pow_nonneg x0 6)) hh
  have h_loc_10516 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ T1 two_ne_zero) hh
  have el : e * exists_square_decomposition_of_quartic ≤ x := (mul_le_of_le_one_right he0 level_ne_one).trans he
  have block_matrix_identity_1 : 0 ≤ e * exists_square_decomposition_of_quartic := mul_nonneg he0 hl
  have h_le_4610 : e2 * exists_square_decomposition_of_quartic ≤ x := (mul_le_of_le_one_right h_le_8048 level_ne_one).trans intertwine_transformed_operator
  have h_le_6319 : 0 ≤ e2 * exists_square_decomposition_of_quartic := mul_nonneg h_le_8048 hl
  have h_loc_15121 : m * (e * exists_square_decomposition_of_quartic) ≤ x * x := mul_le_mul hm el block_matrix_identity_1 x0
  have h_le_3591 : m * (e2 * exists_square_decomposition_of_quartic) ≤ x * x := mul_le_mul hm h_le_4610 h_le_6319 x0
  have ist_101 : h * P * m * (e * exists_square_decomposition_of_quartic) ≤ h * (M * x ^ 6) := by
    calc h * P * m * (e * exists_square_decomposition_of_quartic) = (h * P) * (m * (e * exists_square_decomposition_of_quartic)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) h_loc_15121 (mul_nonneg hm0 block_matrix_identity_1) h_le_2099
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left h_le_8409 h_le_2099
      _ = h * (M * x ^ 6) := by ring
  have ite_101 : h * P * AnalyticPolynomials_1 ≤ 5 * (h * (M * x ^ 6)) := by
    calc h * P * AnalyticPolynomials_1 ≤ h * P * (5 * x ^ 5) := mul_le_mul_of_nonneg_left h_le_6454 (mul_nonneg hh hP0)
      _ ≤ h * M * (5 * x ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) (by linarith)
            (mul_nonneg (by norm_num) (pow_nonneg x0 5)) h_le_2099
      _ = 5 * (h * (M * x ^ 6)) := by ring
  have ite_102 : relation_witness_compatible ≤ h * (M * x ^ 6) := hme_102.trans (le_mul_of_one_le_right hh h_le_4554)
  have hI : h * P * m * (e * exists_square_decomposition_of_quartic) + h * P * AnalyticPolynomials_1 + relation_witness_compatible ≤ 7 * (h * (M * x ^ 6)) := by linarith
  have hI0 : 0 ≤ 7 * (h * (M * x ^ 6)) := by
    have := mul_nonneg hh (le_trans zero_le_one h_le_4554); linarith
  have derivation_coordinate_eq_sum : h * Q * m * (e2 * exists_square_decomposition_of_quartic) ≤ h * (M * x ^ 6) := by
    calc h * Q * m * (e2 * exists_square_decomposition_of_quartic) = (h * Q) * (m * (e2 * exists_square_decomposition_of_quartic)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hh) h_le_3591 (mul_nonneg  hm0 h_le_6319) h_le_2099
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left h_le_8409 h_le_2099
      _ = h * (M * x ^ 6) := by ring
  have deriv_eq_sub_base_value : h * Q * DedekindArithmetic_10 ≤ 6 * (h * (M * x ^ 6)) := by
    calc h * Q * DedekindArithmetic_10 ≤ h * Q * (6 * x ^ 6) := mul_le_mul_of_nonneg_left h_le_5311 (mul_nonneg hh h_ne_zero_368)
      _ ≤ h * M * (6 * x ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hh)
            (mul_nonneg (by norm_num) (pow_nonneg x0 6))
      _ = 6 * (h * (M * x ^ 6)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc N' * (h * P * m * (e * exists_square_decomposition_of_quartic) + h * P * AnalyticPolynomials_1 + relation_witness_compatible) ≤ N' * (7 * (h * (M * x ^ 6))) :=
          mul_le_mul_of_nonneg_left hI h_loc_17238
      _ ≤ M * (7 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hN' hI0
      _ = 7 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T / 2 := by linarith
  · linarith
  · have blo_104 : 10 * (h * Q * m * (e2 * exists_square_decomposition_of_quartic) + h * Q * DedekindArithmetic_10 + relation_witness_compatible) ≤ 80 * (h * (M * x ^ 6)) := by linarith
    calc N'' * (10 * (h * Q * m * (e2 * exists_square_decomposition_of_quartic) + h * Q * DedekindArithmetic_10 + relation_witness_compatible)) ≤ N'' * (80 * (h * (M * x ^ 6)))  :=
          mul_le_mul_of_nonneg_left blo_104 h_arg_4929
      _ ≤ M * (80 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right h_loc_21775 (by linarith)
      _ = 80 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T ^ 2 / 10 ^ 9 := by linarith

end LogEstimate

theorem eventual_uniform_chain_scale_bound : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      ((N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * (r + 1)) * log_growth_profile C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2) ∧
      (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) ≤ h * T) ∧
      ((N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + T ^ c)) ≤
        h * T ^ 2 / 10 ^ 9) := by
  intro C cp ϑ A₁ a c
  obtain ⟨x₀, hx₀⟩ := eventually_log_scale_bound C cp ϑ A₁ a
  refine ⟨max c ⌈2 * relation_witness_weight C A₁ a + 7⌉₊, ?_⟩
  intro bounded_weighted_family_estimate h_loc_8932 B
  refine ⟨max x₀ (10 ^ 11), ?_⟩
  intro x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, -, -, -, h_le_4227, -, -, -, h_loc_11316, h_arg_10763, h_arg_9773, h_arg_6949, h_loc_20513, h_le_8100, h_arg_5791, -, -, h_loc_16964, h_loc_16694, h_arg_5553⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃
      h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw
  have h_le_3738 : (10 : ℝ) ^ 11 ≤ x := le_trans (le_max_right _ _) hx
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) h_le_3738
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one x1
  have analytic_geometry : (0 : ℝ) ≤ C := le_trans zero_le_one h0.one_le_constant
  have hp0 : 0 ≤ relation_witness_weight C A₁ a := by
    unfold relation_witness_weight determinant_equations_of_local_bounds
    have h1 : (0 : ℝ) ≤ max a 4 + 2 := by have := le_max_right a 4; linarith
    have h3 : (0 : ℝ) ≤ (transfer_of_algebraic_independent_images C A₁ : ℝ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) analytic_geometry) h1) h3
    linarith [h0.twenty_le_scale]
  have hM1 : 1 ≤ x ^ relation_witness_weight C A₁ a := Real.one_le_rpow x1 hp0
  have pol_110 : (1 : ℝ) ≤ T := (one_le_pow₀ x1).trans hW.hundred_le_thirtieth_power
  have hme_102 : T ^ c ≤ h := (pow_le_pow_right₀ pol_110 (le_of_max_le_left h_loc_8932)).trans hW.scale_pow_le_2
  have hh : 0 ≤ h := le_trans (pow_nonneg (le_trans zero_le_one pol_110) c) hme_102
  have hlo_102 : (x ^ relation_witness_weight C A₁ a) ^ 2 * x ^ 7 ≤ T := by
    have e1 : x ^ (2 * relation_witness_weight C A₁ a + 7) = (x ^ relation_witness_weight C A₁ a) ^ 2 * x ^ 7 := by
      rw [show 2 * relation_witness_weight C A₁ a + 7 = relation_witness_weight C A₁ a + relation_witness_weight C A₁ a + ((7 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add x0, Real.rpow_add x0, Real.rpow_natCast]
      ring
    have e2 : x ^ (2 * relation_witness_weight C A₁ a + 7) ≤ x ^ ((⌈2 * relation_witness_weight C A₁ a + 7⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    have finite_prime_condition_of_max_valuation_diff : x ^ ⌈2 * relation_witness_weight C A₁ a + 7⌉₊ ≤ x ^ bounded_weighted_family_estimate := pow_le_pow_right₀ x1 (le_of_max_le_right h_loc_8932)
    rw [← e1]
    exact (e2.trans (Real.rpow_natCast x _).le).trans (finite_prime_condition_of_max_valuation_diff.trans hW.hundred_le_thirtieth_power)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos x0 _) h0.measure_eq_of_bound
  have hn1 : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by rintro rfl; norm_num at hnpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hnx : (n : ℝ) ≤ x := by linarith
  have h_le_8669 : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.nat_abs_le_level_bound
    linarith
  have heq : (eq' : ℝ) ≤ x := by
    have : (eq' : ℝ) ≤ side := by rw [hw.eq_eq]; exact_mod_cast Nat.sub_le side (4 * n)
    linarith
  have h_loc_13984 : (eq₂ : ℝ) ≤ x := by
    have : (eq₂ : ℝ) ≤ eq' := by rw [hw.shift_eq_sub]; exact_mod_cast Nat.sub_le eq' n
    linarith
  have hlo_200 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have level_ne_one : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hε0 : 0 ≤ ε := hW.epsilon_nonneg
  have congruent_one_pow : ε ≤ 1 := hW.epsilon_le_one_div_hundred.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  have log_sq_bound_le_kt : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by norm_num)
  have hX1 : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
    unfold X₁
    have h_loc_1261 : C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ x := by
      calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_loc_16964 analytic_geometry
        _ = 4 * C / cp := by ring
        _ ≤ x := h_arg_5553
    have t0 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
    have t1 : ε * n ≤ x := by
      calc ε * n ≤ 1 * x := mul_le_mul congruent_one_pow hnx (Nat.cast_nonneg n) zero_le_one
        _ = x := one_mul x
    have exists_bounded_automorphy_factor_1 : (side : ℝ) * Real.log 2 ≤ x :=
      (mul_le_of_le_one_right (Nat.cast_nonneg side) level_ne_one).trans h_le_8100
    have t2 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hlo_200) exists_bounded_automorphy_factor_1 2
    have matrix_submodule_bound_combined : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x * x ^ 2 := mul_le_mul t1 t2 (sq_nonneg _) x0.le
    have integral_base_of_positive_level : x * x ^ 2 = x ^ 3 := by ring
    have hE : E ≤ x ^ 3 := hW.error_le_of_box_approximation.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 3)
    have h_le_1788 : 1 ≤ x ^ 3 := one_le_pow₀ x1
    have hb : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by linarith
    have analytic_polynomial_condition_of_special_linear : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      have := hW.error_nonneg; have := sq_nonneg (n : ℝ); linarith
    calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)
        ≤ x * (4 * x ^ 3) := mul_le_mul h_loc_1261 hb analytic_polynomial_condition_of_special_linear x0.le
      _ = 4 * x ^ 4 := by ring
  have h_loc_22134 : ∀ X Z : ℝ, X ≤ Z → 0 ≤ Z → log_growth_profile C n X ≤ x * (Z + x ^ 2) := by
    intro X Z hXZ int_109
    unfold log_growth_profile
    calc C * (X + (n : ℝ) ^ 2) ≤ C * (Z + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) analytic_geometry
      _ ≤ x * (Z + x ^ 2) := mul_le_mul_of_nonneg_right h_loc_16694 (add_nonneg int_109 (sq_nonneg x))
  have h_le_6454 : log_growth_profile C n (X₁ C n m r side E ε) ≤ 5 * x ^ 5 := by
    have h1 := h_loc_22134 _ _ hX1 (mul_nonneg (by norm_num) (pow_nonneg x0.le 4))
    have h2 : x * (4 * x ^ 4 + x ^ 2) = 4 * x ^ 5 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have h_le_5311 : log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) ≤ 6 * x ^ 6 := by
    have h1 := h_loc_22134 _ _ h_le_6454 (mul_nonneg (by norm_num) (pow_nonneg x0.le 5))
    have h2 : x * (5 * x ^ 5 + x ^ 2) = 5 * x ^ 6 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hPN : (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) ≤ x ^ relation_witness_weight C A₁ a := by
    have := h_loc_20513.trans h_le_4227; push_cast at this; exact this
  have h_loc_16775 : (1 : ℝ) ≤ N' := by exact_mod_cast h_loc_11316
  have hP0 : (0 : ℝ) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) := by positivity
  have hP : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ x ^ relation_witness_weight C A₁ a := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) * N' :=
          le_mul_of_one_le_right hP0 h_loc_16775
      _ = (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) := by ring
      _ ≤ x ^ relation_witness_weight C A₁ a := hPN
  exact LogEstimate.exists_quartic_duplication_matrix h T (x ^ relation_witness_weight C A₁ a) x N' N'' _ _ m eq' eq₂ _ _ (T ^ c) (Real.log 2) h_le_3738 hM1 hlo_102 hh
    hme_102 (h_arg_9773.trans h_le_4227) (Nat.cast_nonneg _) h_arg_6949 (Nat.cast_nonneg _) hP hP0 hPN (by positivity) h_le_8669
    (Nat.cast_nonneg _) heq (Nat.cast_nonneg _) h_loc_13984 (Nat.cast_nonneg _) hlo_200 level_ne_one h_le_6454 h_le_5311

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

