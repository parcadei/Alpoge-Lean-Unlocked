module
public import P.FiniteSupportFinitePlaceOrder_M46181

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain Real Module AbcStatement_1 Height

theorem height_bound_of_local_conditions : ∀ (_ : dedekind_ideal_factorization_condition) (_ : dedekind_valuation_condition_7), ideal_norm_estimate_2 := by
  intro h₁ h₂ F _ _ x
  have h := h₁ F x⁻¹
  simpa only [h₂ F, Int.cast_neg, neg_neg, logHeight₁_inv] using h

end w_arith.IntegralWeierstrassModels_2
