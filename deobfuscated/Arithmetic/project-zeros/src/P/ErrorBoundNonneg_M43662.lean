module
public import P.FiniteMeasureScaleBounds_M03453
public import P.LocalComponentLifting_M51577

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem error_bound_nonneg (sc : RationalUltrascale) (k : ℕ) : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  exact Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _

theorem first_error_le_fifth (sc : RationalUltrascale) : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)

theorem fifth_error_le_sixth_sq (sc : RationalUltrascale) : sc.T ^ (1 / 2000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [← Real.rpow_add adj_101, ← Real.rpow_mul_natCast adj_101.le]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem lex_error_le_residue_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {τ hh : ℝ} (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-2 : ℝ))
    (log_height_linear_family : 0 ≤ hh) (h_loc_16353 : hh ≤ sc.T) : int_to_lex_product τ hh ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have h_loc_8943 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = sc.T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul adj_101.le]; norm_num
  have h2 : τ * hh ≤ sc.T ^ (-2 : ℝ) * sc.T := mul_le_mul hτ h_loc_16353 log_height_linear_family (by positivity)
  have h3 : sc.T ^ (-2 : ℝ) * sc.T = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one adj_101.ne']; norm_num
  have h4 : sc.T ^ (-(3 : ℝ) / 2) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_lt_382 : (4 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h_loc_8943 (by norm_num)
    have e : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : 4 * sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(1 : ℝ) / 2) := by
    have e : sc.T ^ (-(1 : ℝ) / 2) = sc.T ^ (1 / 2 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [← Real.rpow_add adj_101]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h_lt_382 (by positivity)
  have abv_100 : sc.T ^ (-(1 : ℝ) / 2) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 ^ 2 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_mul_natCast adj_101.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h7 : 3 * τ ^ ((3 : ℝ) / 4) + τ * hh ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 ^ 2 := by linarith
  unfold int_to_lex_product
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * hh) ≤ Real.sqrt (prime_power_residue_family_condition.neg_mul_error_bound sc 5 ^ 2) := Real.sqrt_le_sqrt h7
    _ = prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.sqrt_sq (error_bound_nonneg sc 5)

theorem le_small_rpow_of_pow_le {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 2000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 2000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h2 : Θ ^ (2000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_le_3767 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767]; norm_num
      _ ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem finite_scale_measure_estimate {c : ℕ} (hc : 2000 ≤ c) {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} (hN : FiniteScaleParameters h η β r k₀)
    (hR : FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0) :
    (scale_threshold β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one pol_110
  have hr : (2 * r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have hβ := hN.beta_condition
    have hβ' := hN.beta_le_one_twentieth
    have h_le_2297 : 60 * (r : ℝ) / β ≤ coordinates_of_weight_operator β r := Nat.le_ceil _
    have : 2 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; nlinarith
    linarith
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by unfold scale_threshold; push_cast; ring
  have hΘ : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := le_small_rpow_of_pow_le pol_110 hc hR.env.power_le_tensor_height
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) = (10 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hlo_156 : (2 : ℝ) ≤ (10 : ℝ) ^ (5 / 2 : ℝ) :=
      le_trans (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))
    linarith
  clear hT
  have e : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have h_loc_1937 := hR.weight_coordinate_le_theta
  have exc_101 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
  rw [hρ, e]
  nlinarith

theorem le_sqrt_mul_rpow_of_sq_le {x finite_size_condition_1 T M : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : x ^ 2 ≤ finite_size_condition_1 * T ^ (1 / 1000 : ℝ) * M) :
    x ≤ Real.sqrt |finite_size_condition_1| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
  have e : Real.sqrt (T ^ (1 / 1000 : ℝ)) = T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]; norm_num
  have h' : x ^ 2 ≤ |finite_size_condition_1| * T ^ (1 / 1000 : ℝ) * M :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hM)
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (|finite_size_condition_1| * T ^ (1 / 1000 : ℝ) * M) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt |finite_size_condition_1| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _), e]

theorem height_le_of_sum_bounds {A P S h_arg_13799 δ ε t integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq M finite_size_condition_1 coordinate_sublattice_2 analytic_matrix_data : ℝ}
    (hcone : A ^ 2 - A * δ - P * ε ≤ h_arg_13799) (hS : S ^ 2 ≤ A ^ 2 + analytic_matrix_data * eval_zero_combination_eq_sq ^ 2 * M)
    (h_ne_zero_861 : 0 ≤ A) (hA : A ≤ Real.sqrt |finite_size_condition_1| * t * Real.sqrt M) (hP0 : 0 ≤ P)
    (hP : P ≤ 3 * (Real.sqrt |finite_size_condition_1| * t * Real.sqrt M)) (prime_bound_le : 0 ≤ δ) (hδ : δ ≤ 2 * integral_polynomial_hypothesis_of_aux_conditions * Real.sqrt M + 12 * integral_polynomial_hypothesis_of_aux_conditions)
    (hε0 : 0 ≤ ε) (hε : ε ≤ |coordinate_sublattice_2| * integral_polynomial_hypothesis_of_aux_conditions * Real.sqrt M) (exc_101 : 0 ≤ t) (h_le_2983 : 0 ≤ integral_polynomial_hypothesis_of_aux_conditions) (hte : t * integral_polynomial_hypothesis_of_aux_conditions ≤ eval_zero_combination_eq_sq ^ 2)
    (first_period_eq : 0 ≤ M) (hMs : Real.sqrt M ≤ M) :
    S ^ 2 - (|analytic_matrix_data| + 14 * Real.sqrt |finite_size_condition_1| + 3 * Real.sqrt |finite_size_condition_1| * |coordinate_sublattice_2|) * eval_zero_combination_eq_sq ^ 2 * M ≤ h_arg_13799 := by
  set q := Real.sqrt |finite_size_condition_1| with hq
  set m := Real.sqrt M with hm
  have tan_101 : 0 ≤ q := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = M := Real.mul_self_sqrt first_period_eq
  have h_loc_14764 : A * δ ≤ 14 * q * eval_zero_combination_eq_sq ^ 2 * M := by
    have s1 : A * δ ≤ (q * t * m) * (2 * integral_polynomial_hypothesis_of_aux_conditions * m + 12 * integral_polynomial_hypothesis_of_aux_conditions) :=
      mul_le_mul hA hδ prime_bound_le (by positivity)
    have s2 : (q * t * m) * (2 * integral_polynomial_hypothesis_of_aux_conditions * m + 12 * integral_polynomial_hypothesis_of_aux_conditions) = q * (t * integral_polynomial_hypothesis_of_aux_conditions) * (2 * (m * m) + 12 * m) := by ring
    have mul_vec_eq_zero_of_det_ne_zero : 2 * (m * m) + 12 * m ≤ 14 * M := by rw [hmm]; linarith
    have determinant_product_equations_of_pos : q * (t * integral_polynomial_hypothesis_of_aux_conditions) * (2 * (m * m) + 12 * m) ≤ q * (t * integral_polynomial_hypothesis_of_aux_conditions) * (14 * M) :=
      mul_le_mul_of_nonneg_left mul_vec_eq_zero_of_det_ne_zero (by positivity)
    have det_102 : q * (t * integral_polynomial_hypothesis_of_aux_conditions) * (14 * M) ≤ q * eval_zero_combination_eq_sq ^ 2 * (14 * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte tan_101) (by positivity)
    nlinarith
  have hPε : P * ε ≤ 3 * q * |coordinate_sublattice_2| * eval_zero_combination_eq_sq ^ 2 * M := by
    have s1 : P * ε ≤ (3 * (q * t * m)) * (|coordinate_sublattice_2| * integral_polynomial_hypothesis_of_aux_conditions * m) := mul_le_mul hP hε hε0 (by positivity)
    have s2 : (3 * (q * t * m)) * (|coordinate_sublattice_2| * integral_polynomial_hypothesis_of_aux_conditions * m) = 3 * q * |coordinate_sublattice_2| * (t * integral_polynomial_hypothesis_of_aux_conditions) * (m * m) := by ring
    have mul_vec_eq_zero_of_det_ne_zero : 3 * q * |coordinate_sublattice_2| * (t * integral_polynomial_hypothesis_of_aux_conditions) * (m * m) ≤ 3 * q * |coordinate_sublattice_2| * eval_zero_combination_eq_sq ^ 2 * (m * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte (by positivity)) (by positivity)
    rw [hmm] at s2 mul_vec_eq_zero_of_det_ne_zero
    linarith
  have h_le_1955 : analytic_matrix_data * eval_zero_combination_eq_sq ^ 2 * M ≤ |analytic_matrix_data| * eval_zero_combination_eq_sq ^ 2 * M := by
    have : 0 ≤ eval_zero_combination_eq_sq ^ 2 * M := by positivity
    nlinarith [le_abs_self analytic_matrix_data]
  nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
