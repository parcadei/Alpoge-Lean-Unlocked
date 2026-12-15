module
public import Mathlib
public import P.ExistsAevalCompatibleSpecialization_M56185

@[expose] public section

noncomputable section
namespace com_125.analytic_differentiability_condition_24

open scoped BigOperators

variable (e al normalized_coordinate_ratio : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def exists_rational_intertwiner_of_weight_vanishing : ℝ := 1 / 2 + e

def recursive_weight_bound : ℝ := 2 * al - 1 - 2 * normalized_coordinate_ratio

def absolute_constant : ℝ := min (1 / 2) (1 - al + normalized_coordinate_ratio)

def T : ℕ → ℝ
  | 0 => min (absolute_constant al normalized_coordinate_ratio) (ω 0 + 1 - exists_rational_intertwiner_of_weight_vanishing e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - exists_rational_intertwiner_of_weight_vanishing e)) (T i + ω i + ω (i + 1) - 2 * e))

def exists_integral_lift_of_integer (i : ℕ) : ℝ := if al - normalized_coordinate_ratio < T e al normalized_coordinate_ratio ω i then T e al normalized_coordinate_ratio ω i else min (T e al normalized_coordinate_ratio ω i) normalized_coordinate_ratio

def local_component_lifting (i : ℕ) : ℝ := T e al normalized_coordinate_ratio ω i - exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i

def q (i : ℕ) : ℝ := exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i + ∑ l ∈ Finset.Ioo i n, (T e al normalized_coordinate_ratio ω l + exists_integral_lift_of_integer e al normalized_coordinate_ratio ω l)

def p (i : ℕ) : ℝ := q e al normalized_coordinate_ratio ω n i + local_component_lifting e al normalized_coordinate_ratio ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al normalized_coordinate_ratio ω n i

def c' (i : ℕ) : ℝ := ω i + p e al normalized_coordinate_ratio ω n i

def mul_volume_ball_le_lintegral_of_circle_average (i : ℕ) : ℝ := (a' e al normalized_coordinate_ratio ω n (i + 1) + c' e al normalized_coordinate_ratio ω n i) / 2

def running_minimum : ℕ → ℝ
  | 0 => a' e al normalized_coordinate_ratio ω n 0
  | i + 1 => min (a' e al normalized_coordinate_ratio ω n (i + 1)) (mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i)

def evaluate_siegel_family (i : ℕ) : ℝ := max (c' e al normalized_coordinate_ratio ω n i) (mul_volume_ball_le_lintegral_of_circle_average e al normalized_coordinate_ratio ω n i)

def variable_degree_and_coeff_sum_le (i : ℕ) : ℝ := RealMeasure_1.function_adjusted_bound (recursive_weight_bound al normalized_coordinate_ratio) e ω i

def index_scale (i : ℕ) : ℝ := RealMeasure_1.adjusted_scale_bound e ω i

def index_weight (i : ℕ) : ℝ := p e al normalized_coordinate_ratio ω n i + variable_degree_and_coeff_sum_le e al normalized_coordinate_ratio ω i + exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i

def index_weight_2 (i : ℕ) : ℝ := q e al normalized_coordinate_ratio ω n i + index_scale e ω i - exists_integral_lift_of_integer e al normalized_coordinate_ratio ω i

def d (i : ℕ) : ℝ := index_weight e al normalized_coordinate_ratio ω n i - index_weight_2 e al normalized_coordinate_ratio ω n i

structure CubicSplittingHeightData (i₀ : ℕ) : Prop where
  ramification_index_pos : 0 < e
  linear_count_le_log_cube : e ≤ 1 / 4
  alpha_nonneg_1 : 0 ≤ al
  exists_uniform_power_bound_1 : al ≤ 1
  ratio_pos_1 : 0 < normalized_coordinate_ratio
  weight_nonneg_4 : ∀ i, 0 ≤ ω i
  separator_swap : Antitone ω
  period_product_eq_zero_of_commute : ∀ i, i₀ ≤ i → ω i = 0
  exists_square_configuration : ∀ i, ω i ≤ ω (i + 1) + max (recursive_weight_bound al normalized_coordinate_ratio) 0
  measure_eq_of_bound : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end com_125.analytic_differentiability_condition_24
