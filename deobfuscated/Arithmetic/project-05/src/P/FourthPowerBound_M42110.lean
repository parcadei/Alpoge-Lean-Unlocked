import P.DegreeParameterBound_M52998
import P.ModelHeightCondition_M51804

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.E.finite_set_log_bound w_arith.Tow_100

def prime_ideal_bound_of_uniform_cardinality : Prop := ∀ B : ℕ → ℕ → ℕ, uniform_cardinality_bound DifferentialHypotheses B → ∀ d q t : ℕ, 3 ≤ q →
  prime_ideal_bound_condition_2 d q (1 / (t + 1)) (combined_parameter_bound B d q t)

def fourth_power_bound_1 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * degree_growth_bound_5 q t ≤ 2 ^ (degree_growth_bound_2 d q t + 6) →
  degree_parameter_bound d q t ^ 4 ≤ 2 ^ (4 * degree_growth_bound_2 d q t + 40)

def fourth_power_bound_transfer : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * degree_growth_bound_5 q t ≤ 2 ^ (degree_growth_bound_2 d q t + 6) →
  degree_parameter_bound d q t ^ 4 ≤ 2 ^ (4 * degree_growth_bound_2 d q t + 40) → rooted_direction_relation 1 (degree_growth_bound_2 d q t) 100 (polynomial_complexity_bound_of_functions d q t) →
  rooted_direction_relation 1 (4 * degree_growth_bound_2 d q t + 130) 160 (combined_parameter_bound prime_residue_bound_of_binary_bound d q t)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
