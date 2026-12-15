module
public import P.AdjointInvariantProjector_M93831
public import P.LogSqrtErrorNonneg_M15923
public import P.ProjectiveHeightErrorBound_M78423

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.LogarithmicWeight

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

def scale_error_term (T S Hx : ℝ) : ℝ :=
  S ^ 10 * (20 * Real.sqrt Hx * (1 + Real.log (Real.sqrt Hx / (1 / (4 * T * S ^ 10)))))

def height_error_scale (S Hx : ℝ) : ℝ := S ^ 10 * (2000 * (Real.sqrt Hx + 1))

def point_height (intermediate_field_matrix_condition_8 T S M β n z t L D W ε h_arg_13799 h_arg_3051 o R : ℝ) : ℝ :=
  D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
    t * L * (h_arg_13799 + h_arg_3051 ^ 2 / (2 * S ^ 10)) + intermediate_field_matrix_condition_8 * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
    height_error_scale S (3 * z * M) +
    2000 * (R + scale_error_term T S (3 * z * M) + 4) * Real.log (32 * (R + scale_error_term T S (3 * z * M) + 4) * T)

theorem frame_projector_bound (intermediate_field_matrix_condition_8 : ℝ) (intermediate_field_matrix_2 : 0 < intermediate_field_matrix_condition_8) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ),
    AdjointInvariantProjector c sc g S z → ∀ (σ : Type) [Fintype σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ),
    Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (R D o ε L W h_arg_13799 h_arg_3051 : ℝ), 1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ →
      0 ≤ ε → ε ≤ 1 → 0 ≤ L → L ≤ 2 * z → 0 ≤ W →
      h_arg_13799 ≤ 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) →
      0 ≤ h_arg_3051 → h_arg_3051 ≤ Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      2 * (R + scale_error_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) ≤ 4 * sc.T ^ 2 ∧
      2 * (R + scale_error_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) + 1 ≤
        2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
      point_height intermediate_field_matrix_condition_8 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (ultrascale_ball_weight sc g) L D W ε h_arg_13799 h_arg_3051 o R ≤
        2 * g.β * sc.T ∧
      point_height intermediate_field_matrix_condition_8 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (ultrascale_ball_weight sc g) L D W ε h_arg_13799 h_arg_3051 o R ≤
        D - W + ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := by
  refine ⟨10 ^ 6 + ⌈intermediate_field_matrix_condition_8⌉₊ + 40, fun c hc sc g S z h_loc_4049 σ _ N a q Ω hF hcard R D o ε L W h_arg_13799 h_arg_3051 hR1 hRT hD0 h_loc_12926
    h_le_1001 ho hε0 congruent_one_pow h_lt_325 hL hW h_loc_24872 h_lt_528 h_loc_13118 => ?_⟩
  obtain ⟨⟨-, -⟩, h_loc_16275⟩ := h_loc_4049.log_terms_le_fractional_powers
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_6305 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_620 : sc.T ^ c ≤ g.β := h_loc_16275.2.2.1
  have h_ne_zero_1056 : 0 < g.β := by linarith
  obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hcard
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hlo : 0 < sc.lo := lt_of_lt_of_le (pow_pos (mul_pos h_ne_zero_1056 (by linarith)) c) h_loc_16275.2.2.2.1
  have hY : 0 < sc.Y := lt_of_lt_of_le hlo (le_trans (sc.exists_computable_growth_exponent P hP).1 (sc.exists_computable_growth_exponent P hP).2)
  have tan_101 : (0 : ℝ) < q α :=
    lt_of_lt_of_le (mul_pos (pow_pos hY _) (pow_pos (mul_pos h_ne_zero_1056 (by linarith)) c)) (hF.one_le_place_scale α)
  have module_condition_of_extension : 0 < q α := by exact_mod_cast tan_101
  have h_mem_2487 : (1 : ℝ) ≤ Ω α := by exact_mod_cast Nat.pos_of_dvd_of_pos (hF.omega_dvd_modulus α) module_condition_of_extension
  have h_loc_2425 : sc.T ^ c ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) h_mem_2487) (hF.pow_mul_weight_le α)
  have h_loc_19533 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9, sc.hundred_le_thirtieth_power]
  have bounded_integral_weighted_coeff : (c : ℝ) ≤ z := by
    calc (c : ℝ) ≤ c * Real.log sc.T := le_mul_of_one_le_right (by positivity) h_loc_19533
      _ = Real.log (sc.T ^ c) := (Real.log_pow sc.T c).symm
      _ ≤ Real.log (q α) := Real.log_le_log (by positivity) h_loc_2425
      _ ≤ z := hF.measure_eq_1 α
  have hcR : ((10 ^ 6 + ⌈intermediate_field_matrix_condition_8⌉₊ + 40 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at hcR
  have h_ne_zero_6 : (10 : ℝ) ^ 6 ≤ z := by linarith [(Nat.cast_nonneg ⌈intermediate_field_matrix_condition_8⌉₊ : (0 : ℝ) ≤ ⌈intermediate_field_matrix_condition_8⌉₊)]
  have h_mem_158 : z ≤ S := h_loc_4049.valuation_bound_of_transcendental_ratio
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hST : S ^ 40 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hS1 (by omega)) h_loc_4049.pow_le_scale_1
  have h_loc_22088 : sc.T ^ 4 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_le_620
  have hCS : intermediate_field_matrix_condition_8 ≤ S := by linarith [Nat.le_ceil intermediate_field_matrix_condition_8]
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hM
  have h_le_5071 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.eight_le_level
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; exact one_le_mul_of_one_le_of_one_le h_le_5071 hN1
  have h_loc_11725 : M ≤ S * sc.T ^ (1 / 10 : ℝ) := by
    rw [hM]; push_cast
    exact mul_le_mul hF.card_le hF.period_index_le_exp (Nat.cast_nonneg _) (by linarith)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have hnz : (sc.n : ℝ) ≤ z := h_loc_4049.scale_error_le_fourth_pow
  have exc_101 : 0 ≤ ultrascale_ball_weight sc g := by unfold ultrascale_ball_weight; positivity
  have ht : ultrascale_ball_weight sc g ≤ 2 * sc.n * g.β := by
    unfold ultrascale_ball_weight
    have := mul_le_mul_of_nonneg_left h_loc_4049.exp_le_pow_mul_exp (by positivity : (0 : ℝ) ≤ sc.n * g.β)
    linarith
  obtain ⟨h_arg_9861, h1, h2⟩ := LogarithmBound.log_sqrt_error_nonneg h_ne_zero_6 h_mem_158 hST hM1 h_loc_11725 hR1 hRT
  have h4 := tuple_height_mono_and_coordinate_bound.projective_height_error_bound (C := intermediate_field_matrix_condition_8) (D := D) (h_arg_13799 := h_arg_13799) intermediate_field_matrix_2 hCS h_ne_zero_6 h_mem_158 hST h_loc_22088 hM1 hn1 hnz exc_101 ht
    h_lt_325 hL hW hε0 congruent_one_pow h_le_1001 ho h_loc_24872 h_lt_528 h_loc_13118 hR1 h_arg_9861 h1
  have h_loc_2751 : point_height intermediate_field_matrix_condition_8 sc.T S M g.β sc.n z (ultrascale_ball_weight sc g) L D W ε h_arg_13799 h_arg_3051 o R ≤
      D - W + M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := h4
  refine ⟨h1, h2, ?_, h_loc_2751⟩
  set x : ℝ := sc.T ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have h_ne_zero_906 : x ^ 10 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have integral_polynomial_data_1 : S ^ 4 ≤ x := by
    refine (pow_le_pow_iff_left₀ (by positivity) hx0 (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    rw [h_ne_zero_906, ← pow_mul]; exact hST
  have h_le_3316 : (10 : ℝ) ^ 24 ≤ S ^ 4 := by
    calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 6) ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hx1 : 21 ≤ x := by linarith
  have h_loc_19016 : 20 * ε * sc.n * z ^ 2 + 9 / z ≤ 21 * S ^ 3 := by
    have coordinate_height_bound_one : 9 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h_le_2388 : ε * sc.n * z ^ 2 ≤ S ^ 3 := by
      calc ε * sc.n * z ^ 2 ≤ 1 * z * z ^ 2 := by gcongr
        _ = z ^ 3 := by ring
        _ ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) h_mem_158 3
    linarith [one_le_pow₀ (n := 3) hS1]
  have hMb : M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ sc.T := by
    calc M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ (S * x) * (21 * S ^ 3) :=
          mul_le_mul h_loc_11725 h_loc_19016 (by positivity) (by positivity)
      _ = 21 * S ^ 4 * x := by ring
      _ ≤ x * x * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx1 integral_polynomial_data_1 (by positivity) hx0) hx0
      _ ≤ x ^ 10 := by
          have : x * x * x = x ^ 3 := by ring
          rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = sc.T := h_ne_zero_906
  have hb := mul_le_mul_of_nonneg_left hMb h_ne_zero_1056.le
  have he : M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) = g.β * (M * (20 * ε * sc.n * z ^ 2 + 9 / z)) := by ring
  linarith

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.LogarithmicWeight
