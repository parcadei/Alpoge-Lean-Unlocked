module
public import P.FinitePrimeConditionOfWeierstrass_M83014

@[expose] public section

namespace Corollaries_1

def arithmetic_condition_13 : Prop :=
  weierstrass_polynomial_condition → weierstrass_coefficient_condition → weierstrass_multivariate_condition_2 → weierstrass_system_bound → uniform_nontorsion_height_lower_bound

theorem weierstrass_condition_of_polynomial_and_height (hL : weierstrass_polynomial_condition) (h : arithmetic_condition_13) :
    uniform_nontorsion_bound_of_large_height_bound :=
  fun hC int_109 h_loc_693 ↦ h hL hC int_109 h_loc_693

end Corollaries_1
