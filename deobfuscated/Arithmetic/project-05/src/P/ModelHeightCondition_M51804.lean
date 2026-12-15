import P.DegreeGrowthBound_M34033

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.E.finite_set_log_bound

def twice_parameter_bound_le_pow : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * degree_growth_bound_5 q t ≤ 2 ^ (degree_growth_bound_2 d q t + 6)

def model_height_condition : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * degree_growth_bound_5 q t ≤ 2 ^ (degree_growth_bound_2 d q t + 6) →
  rooted_direction_relation 1 (degree_growth_bound_2 d q t) 40 (degree_growth_parameter_bound q t + 1)

def filtered_model_lift_transfer : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * degree_growth_bound_5 q t ≤ 2 ^ (degree_growth_bound_2 d q t + 6) →
  rooted_direction_relation 1 (degree_growth_bound_2 d q t) 40 (degree_growth_parameter_bound q t + 1) → rooted_direction_relation 1 (degree_growth_bound_2 d q t) 100 (polynomial_complexity_bound_of_functions d q t)

def auxiliary_arithmetic_condition : Prop := ∀ d q t : ℕ, 3 ≤ q → rooted_direction_relation 1 (degree_growth_bound_2 d q t) 100 (polynomial_complexity_bound_of_functions d q t) →
  rooted_direction_relation 7 (degree_growth_bound_2 d q t) 300 (polynomial_matrix_block_bound d q t)

def basic_arithmetic_hypothesis : Prop := ∀ d q t : ℕ, degree_growth_bound_2 d q t + 300 ≤ d + 50 * (q + 6) ^ 2 * (t + 2)

def model_height_condition_mono : Prop := ∀ (d q : ℕ) (δ A A' : ℝ), A ≤ A' → prime_ideal_bound_condition_2 d q δ A → prime_ideal_bound_condition_2 d q δ A'

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
