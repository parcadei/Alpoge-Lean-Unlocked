module

public import P.WeierstrassReductionOfSharpSzpiro_M42979
public import P.ExistsPeriodEndomorphism_M47382
public import P.SharpSzpiroConjectureHolds_M47446
public import P.WeierstrassDedekindProperty_M60338
public import P.FiniteSetConditionHolds_M85204
public import P.SzpiroEstimateOfWeierstrassBounds_M97005
public import P.FinitePlaceValuationNatCastLeOne_M75699
public import P.OnePointOrderMul_M31966
public import P.OnePointOrderMul_M28203
public import P.FinitePlaceOrderNatCastNonneg_M37077
public import P.OnePointOrderMul_M02321
public import P.WeierstrassDedekindCriterion_M83927

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1

theorem sharp_szpiro_1 : sharp_szpiro_conjecture :=
  weierstrass_dedekind_property finite_set_condition_holds_3

theorem elliptic_number_field_bound : local_conductor_szpiro_inequality :=
  szpiro_conjecture_condition_holds szpiro_conjecture_holds_3

theorem szpiro_discriminant_condition_holds : szpiro_discriminant_condition := fun hU =>
  (weierstrass_dedekind_criterion_3 fun ε hε hε' d =>
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, szpiro_conjecture_holds_2 d ε A hε hε' hA elliptic_number_field_bound weierstrass_field_condition_holds_1
      weierstrass_field_bound_holds⟩).2

theorem weierstrass_reduction_theorem : torsion_reduction_principle :=
  weierstrass_reduction_of_sharp_szpiro weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1 sharp_szpiro_1

theorem dedekind_curve_criterion_3 : weierstrass_and_conductor_bounds_condition :=
  local_condition_of_j_bounds weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1 sharp_szpiro_1
    szpiro_conjecture_holds_2 elliptic_number_field_bound weierstrass_field_condition_holds_1 weierstrass_field_bound_holds

theorem dedekind_weierstrass_estimate_2 : weierstrass_reduction_and_threshold_of_bound :=
  weierstrass_bound_of_local_condition dedekind_curve_criterion_3

theorem dedekind_weierstrass_bound_1 : elliptic_prime_condition_2 :=
  curve_bound_of_szpiro_and_auxiliary weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1 sharp_szpiro_1
    szpiro_pairing_condition_holds szpiro_conjecture_holds_1 szpiro_conjecture dedekind_weierstrass_theorem_2

theorem weierstrass_number_field_estimate : j_denominator_radical_height_bound :=
  weierstrass_bound_of_sharp_szpiro weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1 sharp_szpiro_1

theorem dedekind_weierstrass_reduction_1 : serre_uniformity_7 :=
  j_bound_of_sharp_szpiro weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1 sharp_szpiro_1
    szpiro_discriminant_condition_holds

theorem dedekind_weierstrass_criterion_2 : uniform_galois_image :=
  curve_estimate_of_sharp_szpiro weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1 sharp_szpiro_1
    dedekind_weierstrass_statement

end Corollaries_1.WeierstrassArithmetic_3
