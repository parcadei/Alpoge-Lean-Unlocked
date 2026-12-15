module
public import P.ArithmeticProjectorCondition_M22359
public import P.UniformWeierstrassBounds_M66345
public import P.WeierstrassStatement_M74234
public import P.WeierstrassGrowthBound_M76998
public import P.WeierstrassRelation_M90090

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private theorem weierstrass_bound_of_natural_inequality :
    ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt_1 ε K → szpiro_bound_with_loss_and_constant ε K :=
  fun ε K hε hε' hK h ↦ dedekind_weierstrass_theorem_2 ε K hε hε' hK szpiro_conjecture
    (szpiro_conjecture_holds_1 ε K hε hε' hK (szpiro_pairing_condition_holds ε K h))

private theorem naive_height_bound_of_j_radical_bound : sharp_szpiro_condition :=
  weierstrass_bound_of_local szpiro_conjecture_holds_3 szpiro_conjecture_condition_holds weierstrass_field_condition_holds_1
    weierstrass_field_bound_holds sharp_szpiro_estimate_holds dedekind_weierstrass_theorem_1

private theorem twelve_mul_szpiro_ratio_le_naive_height_add_log : sharp_szpiro_conjecture_for_two_cubics :=
  weierstrass_bound_of_comparison weierstrass_integrability weierstrass_measure_estimate_1 sharp_szpiro_bound_holds

theorem dedekind_bound_of_arithmetic_condition (h : discriminant_bound_condition_1) : number_field_height_hypothesis :=
  h szpiro_pairing_condition_holds weierstrass_integral_model_1

theorem number_field_estimate_of_local_condition (h : dedekind_weight_condition) : number_field_degree_hypothesis :=
  h szpiro_pairing_condition_holds szpiro_conjecture_holds_1

theorem dedekind_arithmetic_reduction (h : arithmetic_projector_of_szpiro_conditions) : arithmetic_projector_condition :=
  h szpiro_pairing_condition_holds szpiro_conjecture_holds_1 szpiro_conjecture dedekind_weierstrass_theorem_2

theorem dedekind_condition_of_local_bounds (h_loc_8050 : arithmetic_projector_of_szpiro_conditions) (h : dedekind_and_ideal_conditions_of_projector) :
    szpiro_constant_of_natural_inequality :=
  (h (dedekind_arithmetic_reduction h_loc_8050)).1

theorem arithmetic_ideal_condition_of_local_bounds (h_loc_8050 : arithmetic_projector_of_szpiro_conditions) (h : dedekind_and_ideal_conditions_of_projector) :
    szpiro_bound_of_natural_inequality :=
  (h (dedekind_arithmetic_reduction h_loc_8050)).2

theorem dedekind_reduction (h : different_norm_condition) : number_field_integrality_hypothesis :=
  h weierstrass_equation_identity

theorem number_field_bound_transfer (h : period_lower_bound_of_abc_reduction) : szpiro_bound_of_natural_inequalities :=
  h (sharp_szpiro_of_integrability weierstrass_integrability_theorem weierstrass_measure_theorem)
    (sharp_szpiro_of_polynomial_bound finite_set_condition_holds_3 weierstrass_dedekind_property) weierstrass_bound_of_natural_inequality

theorem dedekind_bound_of_combined_estimates (hDiv : ramification_bound_condition_3) (h_loc_8050 : arithmetic_projector_of_szpiro_conditions)
    (h : discriminant_divisor_bound_reduction) : uniform_szpiro_of_natural_inequality :=
  h hDiv (dedekind_arithmetic_reduction h_loc_8050)

theorem arithmetic_bound_of_integral_condition (h : arithmetic_extension_of_szpiro_bounds) : szpiro_parameter_bounds_of_etale_solution :=
  h szpiro_conjecture_holds_2 (szpiro_conjecture_condition_holds szpiro_conjecture_holds_3) weierstrass_field_condition_holds_1
    weierstrass_field_bound_holds

theorem number_field_integrality_of_dedekind_condition (h : normalized_szpiro_and_j_height_reduction) :
    sharp_szpiro_and_j_height_of_sharp_inequality :=
  h weierstrass_exponential_bound (szpiro_conjecture_condition_holds szpiro_conjecture_holds_3) weierstrass_field_condition_holds_1
    weierstrass_field_bound_holds

theorem dedekind_estimate_transfer (h : szpiro_and_height_with_discriminant_error) : szpiro_exponent_bounds_of_etale_solution :=
  h naive_height_bound_of_j_radical_bound twelve_mul_szpiro_ratio_le_naive_height_add_log

theorem dedekind_extension_of_arithmetic_condition (h : szpiro_and_height_with_normalized_discr) :
    generalized_szpiro_of_sharp_inequality :=
  h naive_height_bound_of_j_radical_bound twelve_mul_szpiro_ratio_le_naive_height_add_log

theorem number_field_condition_of_joint_bounds (h_arg_10461 : arithmetic_extension_of_szpiro_bounds)
    (h : bad_place_j_height_of_conductor_bound) : bad_place_j_height_of_abc_bounds :=
  fun A hA ↦ h A (arithmetic_bound_of_integral_condition h_arg_10461 A hA).2

theorem weierstrass_estimate_of_real_bounds (h_loc_13026 : real_weierstrass_bound) (h_arg_14038 : real_weierstrass_condition_2)
    (h : real_curve_bound_1) : weierstrass_growth_condition_1 :=
  h (h_arg_14038 weierstrass_relation weierstrass_criterion_1 h_loc_13026)

end Corollaries_1
