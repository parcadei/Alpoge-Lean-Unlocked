import P.Place_M41697
import P.LogBoundOfPlaceEstimates_M08044

namespace w_arith.weighted_order_bound
open E
def prime_power_level_bound (b n k : ℕ) : ℕ := triple_place_condition.logarithmic_partition_size n (2 * k * ConstantFamily_1.comparisonConstant_1 b n (20 * k ^ 4))
def log_card_bound (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def prime_level_bound_of_quaternary_bound (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (log_card_bound a s n k) + 1) * log_card_bound a s n k
def recursive_index_bound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def prime_residue_bound_of_binary_bound : ℕ → ℕ → ℕ → ℕ → ℕ := recursive_index_bound (prime_level_bound_of_quaternary_bound prime_power_level_bound)

def log_index (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ log_index j
def fiber_count_rigidity (j : ℕ) : ℕ := 600 * j
def exists_adjoin_coeffs_of_valuation_cover (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def logarithmic_index (j : ℕ) : ℕ := 10 * exists_adjoin_coeffs_of_valuation_cover j * (2 * log_index j + 5)
def growth_index_2 (j : ℕ) : ℕ := 2 * logarithmic_index j + 77 * exists_adjoin_coeffs_of_valuation_cover j
def size (j : ℕ) : ℕ := cubic_place_bound (fiber_count_rigidity j) (growth_index_2 j) (MultivariatePolynomialCoefficients.polynomial_rank_bound 2 (depth j) (growth_index_2 j))
def height_error_term (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * fiber_count_rigidity j + 5) 2 (depth j + 1) (size j) + 2
end w_arith.weighted_order_bound

noncomputable section
namespace w_arith.weighted_order_bound
open E Ari_102

def iteration_bound_condition (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : FiniteVariableData) (b : ℕ), T.AdmissibleHeightParameters → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → finite_variable_packing_condition T (F b T.n T.k) (F b T.n T.k)
def uniform_cardinality_bound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def finite_log_bound_2 : Prop := triple_place_condition.logarithmic_sum_condition → iteration_bound_condition prime_power_level_bound
def logarithmic_sum_bound : Prop := MultivariatePolynomialCoefficients.bounded_period_expansion MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound → ∀ F, iteration_bound_condition F → uniform_cardinality_bound finite_atlas_condition (prime_level_bound_of_quaternary_bound F)
def finite_log_condition_1 : Prop := ∀ F, uniform_cardinality_bound finite_atlas_condition F → uniform_cardinality_bound DifferentialHypotheses (recursive_index_bound F)

def finite_measure_scale_bounds_of_large_param : Prop := ∀ h t : ℕ, 1000 ≤ t →
  witt_lift_polynomial_condition.FiniteMeasureScaleBounds 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def parameter_size_condition_1 : Prop := ∀ j : ℕ, 2 ≤ j → BoundedSpecialization j (fiber_count_rigidity j) (depth j) (logarithmic_index j) (growth_index_2 j) ∧ 1000 ≤ exists_adjoin_coeffs_of_valuation_cover j ∧
  3 * fiber_count_rigidity j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def finite_logarithmic_condition : Prop := finite_measure_scale_bounds_of_large_param → parameter_size_condition_1 → theta_value_table_of_measure_scale_bounds → polynomial_bound_of_theta_value_table →
  ∀ B, uniform_cardinality_bound DifferentialHypotheses B → ∀ j, 2 ≤ j → place_polynomial_bound_condition j (height_error_term B j)
def finite_log_bound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def finite_set_log_bound : Prop := ∀ j : ℕ, 2 ≤ j → height_error_term prime_residue_bound_of_binary_bound j ≤ AbcStatement_1.tower_1 2 (36 * j + 107)
def finite_log_bound_of_estimate : Prop := finite_log_bound → finite_set_log_bound
def natural_inequality_of_tower_bound : Prop := ∀ n B x : ℕ, B ≤ AbcStatement_1.tower_1 2 x → place_polynomial_bound_condition (n + 2) B →
  AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (x + 1) : ℕ)
def logarithmic_bound_condition (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement_1.naturalRadical_1 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def finite_log_condition_6 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement_1.tower_1 2 (A * j + C), place_polynomial_bound_condition j B) →
  logarithmic_bound_condition A (A + C + 1 : ℕ)

section
variable (span : MultivariatePolynomialCoefficients.bounded_period_expansion MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound) (elim : MultivariatePolynomialCoefficients.IntegralPolynomialTests)
  (aux : witt_lift_polynomial_condition.multivariate_polynomial_hypothesis_3) (level : triple_place_condition.logarithmic_sum_condition) (arithmetic_polynomial_holds : finite_log_bound_2) (loc : logarithmic_sum_bound)
  (exists_homogeneous_substitution : finite_log_condition_1) (log_terms_le_fractional_powers : finite_measure_scale_bounds_of_large_param) (par : parameter_size_condition_1) (cert : substitution_of_integral_polynomial_tests) (exists_level_fixing_number_field : exponent_substitution_filtration_and_rename)
  (homogeneous_elimination_generator : triple_witt_substitution_formula) (polynomial_pair_index : polynomial_gluing_condition) (height_data_reindex : polynomial_extension_hypothesis) (first : place_polynomial_vanishing_condition)
  (second : polynomial_extension_bound_1) (sort : place_mv_polynomial_condition) (negligible_height_of_weight_bound : negligible_height_estimates) (triple : polynomial_extension_reduction) (h_arg_3256 : polynomial_extension_comparison)
  (inv_product_pos_and_le_inv_mul_pow : finite_logarithmic_condition)
include span elim aux level arithmetic_polynomial_holds loc exists_homogeneous_substitution log_terms_le_fractional_powers par cert exists_level_fixing_number_field homogeneous_elimination_generator polynomial_pair_index height_data_reindex first second sort negligible_height_of_weight_bound triple h_arg_3256 inv_product_pos_and_le_inv_mul_pow

theorem log_estimate_height_error (j : ℕ) (hj : 2 ≤ j) : place_polynomial_bound_condition j (height_error_term prime_residue_bound_of_binary_bound j) :=
  inv_product_pos_and_le_inv_mul_pow log_terms_le_fractional_powers par (cert aux elim) (h_arg_3256 negligible_height_of_weight_bound (triple sort) (second exists_level_fixing_number_field (first exists_level_fixing_number_field (height_data_reindex homogeneous_elimination_generator polynomial_pair_index)))) _
    (exists_homogeneous_substitution _ (loc span _ (arithmetic_polynomial_holds level))) j hj
end

theorem abc_natural_inequality_of_tower (inv_product_pos_and_le_inv_mul_pow : ∀ j, 2 ≤ j → place_polynomial_bound_condition j (height_error_term prime_residue_bound_of_binary_bound j)) (tower_1 : finite_set_log_bound) (nat : natural_inequality_of_tower_bound)
    (n : ℕ) : AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (tower_1 _ (by omega)) (inv_product_pos_and_le_inv_mul_pow _ (by omega))

theorem log_bound_of_tower (inv_product_pos_and_le_inv_mul_pow : ∀ j, 2 ≤ j → place_polynomial_bound_condition j (height_error_term prime_residue_bound_of_binary_bound j)) (tower_1 : finite_set_log_bound)
    (h : finite_log_condition_6) : logarithmic_bound_condition (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, tower_1 j hj, inv_product_pos_and_le_inv_mul_pow j hj⟩

end w_arith.weighted_order_bound
