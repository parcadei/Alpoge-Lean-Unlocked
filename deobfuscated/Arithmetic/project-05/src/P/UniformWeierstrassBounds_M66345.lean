module
public import P.FinitePlaceOrder_M44073
public import P.FinitePlaceValuationNatCastLeOne_M75699
public import P.OnePointOrderMul_M31966
public import P.OnePointOrderMul_M28203
public import P.FinitePlaceOrderNatCastNonneg_M37077
public import P.OnePointOrderMul_M02321
public import P.OnePointOrderMul_M14037
public import P.WeierstrassDedekindCriterion_M83927
public import P.PolynomialBoundLtExp_M09842

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private theorem uniform_weierstrass_bounds (h_loc_8485 : minimal_model_invariants_divisibility)
    (h_loc_10044 : szpiro_conjecture_condition) (h_arg_1151 : szpiro_height_bound) (h_arg_108 : szpiro_discriminant_bound_1)
    (h_loc_14065 : szpiro_height_bound_of_etale_solution) (h_arg_880 : szpiro_uniform_condition) (hU : Uniform_1) :
    szpiro_inequality_condition ∧ bilinear_comparison_condition :=
  h_arg_880 fun ε hε hε' d ↦
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, h_loc_14065 d ε A hε hε' hA (h_loc_10044 h_loc_8485) h_arg_1151 h_arg_108⟩

private theorem real_weierstrass_bounds (h_loc_8485 : minimal_model_invariants_divisibility)
    (h_loc_10044 : szpiro_conjecture_condition) (h_arg_1151 : szpiro_height_bound) (h_arg_108 : szpiro_discriminant_bound_1)
    (h_loc_14065 : degree_error_bound_of_szpiro_estimates) (h_arg_880 : szpiro_height_condition) (hU : abc_field_inequality) :
    szpiro_height_condition_2 ∧ szpiro_conductor_condition_1 :=
  h_arg_880 fun ε hε hε' d ↦
    let ⟨C, hC⟩ := hU ε hε d
    ⟨C, h_loc_14065 d ε C hε hε' hC (h_loc_10044 h_loc_8485) h_arg_1151 h_arg_108⟩

theorem dedekind_weierstrass_bound_3 : szpiro_conjecture_2 := fun hU ↦
  (uniform_weierstrass_bounds szpiro_conjecture_holds_3 szpiro_conjecture_condition_holds
    weierstrass_field_condition_holds_1 weierstrass_field_bound_holds szpiro_conjecture_holds_2 weierstrass_dedekind_criterion_3 hU).1

theorem szpiro_discriminant_condition_holds : szpiro_discriminant_condition := fun hU ↦
  (uniform_weierstrass_bounds szpiro_conjecture_holds_3 szpiro_conjecture_condition_holds
    weierstrass_field_condition_holds_1 weierstrass_field_bound_holds szpiro_conjecture_holds_2 weierstrass_dedekind_criterion_3 hU).2

theorem dedekind_weierstrass_comparison_1 : weak_szpiro_conjecture := fun hU ↦
  (real_weierstrass_bounds szpiro_conjecture_holds_3 szpiro_conjecture_condition_holds
    weierstrass_field_condition_holds_1 weierstrass_field_bound_holds weierstrass_exponential_bound szpiro_height_and_conductor_of_degree_error
    hU).1

theorem dedekind_weierstrass_criterion_13 : uniform_szpiro_bound := fun hU ↦
  (real_weierstrass_bounds szpiro_conjecture_holds_3 szpiro_conjecture_condition_holds
    weierstrass_field_condition_holds_1 weierstrass_field_bound_holds weierstrass_exponential_bound szpiro_height_and_conductor_of_degree_error
    hU).2

end Corollaries_1
