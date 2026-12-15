module
public import P.FiniteSupportFinitePlaceOrder_M46181

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain

theorem height_one_prime_spec : dedekind_valuation_condition_7 := by
  intro F _ _ v x
  unfold finite_place_order
  rw [map_inv₀, WithZero.log_inv, neg_neg]

end w_arith.IntegralWeierstrassModels_2
