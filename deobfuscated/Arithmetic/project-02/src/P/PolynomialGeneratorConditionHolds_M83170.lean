import P.AdicLiftingMul_M30466
import P.SumLogLeOfFiberBound_M86606

namespace w_arith.EffectiveForm_1
open IntermediateFieldIndependence_2 IdealGenerators_1

theorem polynomial_generator_condition_holds : polynomial_generator_condition_3 := fun L _ _ _ _ _ _ =>
  { const := filtration_bound_algebra_map_eq_zero L
    add := filtration_bound_add_le L
    mul := adic_lifting_mul L
    inv := filtration_bound_inv L
    rank := filtration_bound_positive_and_finrank L
    zeros := exceptional_places_ncard_le_filtration_bound L
    ord := order_nat_abs_le_filtration_bound L
    le := pole_degree_le_iff_exists_effective_divisor L
    list := exists_indices_with_order_bound L }

end w_arith.EffectiveForm_1
