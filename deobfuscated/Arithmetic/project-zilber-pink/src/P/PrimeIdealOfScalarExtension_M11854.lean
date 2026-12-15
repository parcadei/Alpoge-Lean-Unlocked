import P.PeriodGrowthBounds_M06183
import P.ExistsMonicDivisionDegreeBound_M08360

set_option autoImplicit false
namespace PolynomialMethods.weight_submonoid.PolynomialMatrixSpaces

theorem prime_ideal_of_scalar_extension (aeval_tower_eq_eval_map : K.span_of_bounded_automorphy) : prime_ideal_condition_9 := isolate_weight_component aeval_tower_eq_eval_map
theorem finite_valuation_of_half_support (finite_closure_of_mul_sub_mul : K.finite_valuation_hypothesis) (v1 : K.half_support_integral) : hypersurface_valuation_condition_3 := fun _ _ _ _ _ => valuation_vanishing_transfer finite_closure_of_mul_sub_mul v1

end PolynomialMethods.weight_submonoid.PolynomialMatrixSpaces
