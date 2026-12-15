module
public import P.LocalRepresentationCondition_M94832
public import P.FinitePlaceValuationNatCastLeOne_M55162

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 IsDedekindDomain NumberField Real

theorem finite_place_estimate_5 : weierstrass_descent_condition_1 := by
  intro F _ _ x p hp height_ratio_le
  refine NumberFieldPrimeDivisor.arithmetic_height_of_divisible_orders x hp.one_lt.le fun w hw hwp => height_ratio_le w hwp ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hw
  have h := (w_arith.IntegralWeierstrassModels_2.finite_place_valuation_iff_order F w x hx).1
  by_contra hneg
  exact (not_le.mpr hw) (h.mpr (not_lt.mp hneg))

end w_arith.Variants_1.is_surjective_mod_prime
