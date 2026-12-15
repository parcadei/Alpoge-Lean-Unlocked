module
public import P.CombinedArithmeticConditions_M53852

@[expose] public section

namespace Corollaries_1

theorem weierstrass_bound_of_parameter_condition (c γ : ℕ) (hO : weierstrass_bound_at c γ) :
    parameter_bound_condition_1 c γ :=
  weierstrass_bound_of_auxiliary_estimates c γ hO j_height_upper_bound weierstrass_height_estimate_1

theorem weierstrass_bound_of_joint_conditions (c γ : ℕ) (hO : weierstrass_bound_at c γ)
    (hE : weierstrass_height_bound_3 c γ) : parameter_growth_condition c γ :=
  weierstrass_bound_of_dedekind_condition c γ hO hE number_field_bound_5 j_height_upper_bound
    weierstrass_height_estimate_1 elliptic_field_bound weierstrass_number_field_bound_5
    weierstrass_dedekind_condition_holds

end Corollaries_1
