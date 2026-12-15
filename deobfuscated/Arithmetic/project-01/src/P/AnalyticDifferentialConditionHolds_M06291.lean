import P.DifferentialHeightData_M94968
import P.ExistsQuarticDuplicationMatrix_M18576

set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_differential_condition_holds_2 : eq_zero_of_commute_lefschetz_negative_weight := fun _ _ _ _ _ _ _ _ s c w => binary_lie_comparison_property.exists_quartic_duplication_matrix s.lefschetz_commutator s.hΛ s.nil c w

end ProjectiveVarieties_1.centralizes_rational_vector
