module
public import P.IntermediateFieldPolynomialCondition_M82164

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain

theorem intermediate_field_polynomial_condition_holds_6 : intermediate_field_polynomial_condition_52 := by
  intro F _ _ v x y hx hy
  unfold finite_place_order
  rw [map_mul, WithZero.log_mul ((v.valuation F).ne_zero_iff.mpr hx)
    ((v.valuation F).ne_zero_iff.mpr hy), neg_add]

end w_arith.IntegralWeierstrassModels_2
