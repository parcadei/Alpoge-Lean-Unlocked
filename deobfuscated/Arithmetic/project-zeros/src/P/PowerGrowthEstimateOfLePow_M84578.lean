module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

def log_growth_scale (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure LogarithmicScaleBounds_1 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  log_growth_bound_1 : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  coeff_gap_sub_one : 0 < η
  error_le_inv_two_pow : η ≤ 1 / 10000
  measure_eq_of_bound : 2 ≤ n

def log_scale_bound (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def logarithmic_error_bound (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * log_scale_bound N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def log_growth_bound_2 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (logarithmic_error_bound C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def log_104 (C A : ℝ) (r N₀ κ : ℕ) (h_arg_14000 T o ε : ℝ) : ℝ :=
  C * (C * ε + log_growth_scale T) + C * r ^ 2 * log_scale_bound N₀ κ T o + h_arg_14000 ^ (-A)

def logarithmic_error_bound_1 (C A : ℝ) (r N₀ κ : ℕ) (h_arg_14000 T o ε : ℝ) : ℝ := C * (log_104 C A r N₀ κ h_arg_14000 T o ε + log_growth_scale T)

def weighted_characteristic_integral (C A : ℝ) (r N₀ κ : ℕ) (h_arg_14000 T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + log_growth_scale T) + C * r ^ 2 * log_scale_bound N₀ κ T o + h_arg_14000 ^ (-A) + log_growth_scale T)

def log_scale_error (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * log_scale_bound N₀ κ T o + log_growth_scale T + C / T + log_growth_scale T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def log_growth_profile (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)


def integer_ring_criterion_of_saturation (C : ℝ) : ℕ := ⌈Real.logb 2 C⌉₊ + 3

def eval_two_relation_of_algebraic_coefficients (C cp : ℝ) : ℝ := 100 * C ^ 4 * (1 + 1 / cp) + integer_ring_criterion_of_saturation C + 10

def determinant_equations_of_local_bounds (a : ℝ) : ℝ := max a 4 + 2

def transfer_of_algebraic_independent_images (C A₁ : ℝ) : ℕ := ⌈C⌉₊ + 2 * ⌈A₁⌉₊ + 30

def logarithmic_weight_2 (a x : ℝ) : ℝ := x ^ determinant_equations_of_local_bounds a

def paired_theta_value (C A₁ a x : ℝ) : ℝ := logarithmic_weight_2 a x ^ transfer_of_algebraic_independent_images C A₁

def exists_scaled_theta_polynomials (C A₁ a x : ℝ) : ℝ := paired_theta_value C A₁ a x ^ transfer_of_algebraic_independent_images C A₁

def logarithmic_error_1 (C A₁ a x : ℝ) : ℝ := exists_scaled_theta_polynomials C A₁ a x ^ (30 * transfer_of_algebraic_independent_images C A₁)

def exists_integral_lift_of_integer (A₁ x : ℝ) : ℕ := ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊

def degree_sum_le_cubic_bound (a x : ℝ) : ℕ := ⌈logarithmic_weight_2 a x ^ 25⌉₊

def pow_le_pow_of_exponent_bound (C A₁ a x : ℝ) : ℕ := ⌈exists_scaled_theta_polynomials C A₁ a x ^ (25 * C)⌉₊

def power_growth_estimate_of_le_pow (C A₁ a x : ℝ) : ℕ := ⌈(10 * (exists_scaled_theta_polynomials C A₁ a x ^ C * pow_le_pow_of_exponent_bound C A₁ a x) + logarithmic_error_1 C A₁ a x ^ C) ^ 2⌉₊

def relation_witness_weight (C A₁ a : ℝ) : ℝ := 200 * C * determinant_equations_of_local_bounds a * (transfer_of_algebraic_independent_images C A₁ : ℝ) ^ 3 + 2 * A₁ + 20

structure LogarithmicScaleHypotheses (C cp ϑ A₁ a x η : ℝ) (n m L side : ℕ) : Prop where
  one_le_constant : 1 ≤ C
  coefficient_pos : 0 < cp
  theta_pos_2 : 0 < ϑ
  twenty_le_scale : 20 ≤ A₁
  one_le_x : 1 ≤ x
  log_bound_6 : x ^ (-a) ≤ η
  scale_eq_4 : η ≤ x ^ (-(4 : ℝ))
  measure_eq_of_bound : x ^ ϑ ≤ n
  scale_error_le_fourth_pow : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  m_ge : cp * n ≤ m
  nat_abs_le_level_bound : m ≤ n
  one_le_scale_1 : 1 ≤ L
  matrix_card_le : (L : ℝ) ≤ x ^ a
  mul_log_cube_le : n * Real.log x ^ 3 ≤ side
  dist_le_four_of_shared_coordinate : (side : ℝ) ≤ 2 * n * Real.log x ^ 3

structure PowerScaleSeparation (bounded_weighted_family_estimate : ℕ) (B x a : ℝ) (n : ℕ) (T h Y E ρ o ε U δ : ℝ) : Prop where
  hundred_le_thirtieth_power : x ^ bounded_weighted_family_estimate ≤ T
  scale_pow_le_2 : T ^ bounded_weighted_family_estimate ≤ h
  weighted_log_le : bounded_weighted_family_estimate * Real.log (h * T) ≤ B * Real.log x
  log_scale_le_3 : Real.log Y ≤ B * Real.log x
  height_mul_time_le : 1 ≤ Y
  error_nonneg : 0 ≤ E
  error_le_of_box_approximation : E ≤ (n : ℝ) ^ 3
  total_degree_le : ρ ≤ x ^ a
  offset_nonneg : 0 ≤ o
  valuation_le_one_of_integral_model : o ≤ T ^ (-(7 / 10 : ℝ))
  epsilon_nonneg : 0 ≤ ε
  epsilon_le_one_div_hundred : ε ≤ (n : ℝ) ^ (-(2 : ℝ))
  delta_nonneg_1 : 0 ≤ δ
  hundred_le_u_of_scale_separation : T ^ (1 / 1000 : ℝ) / 4 ≤ U
  root_submonoid_le : U ≤ T ^ (1 / 1000 : ℝ) / 2

structure ChainParameterIdentities (C cp A₁ a x η : ℝ) (n m side : ℕ) (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ)
    (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ) : Prop where
  chain_conditions_eq : ChainMatrixConditions = eval_two_relation_of_algebraic_coefficients C cp
  map_eq_sum_single : A = A₁ + 4
  r_eq : r = ⌊cp * m / 2⌋₊
  k₀_eq : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋
  modulus_eq_prod : N₀ = degree_sum_le_cubic_bound a x
  kappa_eq_ceil_inv_sq : κ = exists_integral_lift_of_integer A₁ x
  auxiliary_index_eq : N' = pow_le_pow_of_exponent_bound C A₁ a x
  count_eq_growth : N'' = power_growth_estimate_of_le_pow C A₁ a x
  eq_eq : eq' = side - 4 * n
  product_le_two_pow : e₁ = eq' - integer_ring_criterion_of_saturation C * n
  shift_eq_sub : eq₂ = eq' - n
  shifted_exponent_eq : e₁' = e₁ - n
  final_exponent_eq : e₃ = e₁' - n
  log_value_eq : h_arg_10458 = logarithmic_weight_2 a x
  log_parameter_eq : h_arg_14000 = paired_theta_value C A₁ a x
  log_scale_eq : h_arg_2544 = exists_scaled_theta_polynomials C A₁ a x
  log_parameter_eq_1 : h_arg_11184 = logarithmic_error_1 C A₁ a x

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
