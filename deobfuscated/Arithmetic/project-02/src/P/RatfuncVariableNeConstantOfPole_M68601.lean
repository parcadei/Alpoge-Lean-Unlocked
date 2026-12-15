import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace RationalFinsupp

variable {k : Type} [Field k] [IsCurveFunctionField k (RatFunc k)]

private theorem ratfunc_variable_ne_constant_of_pole (hC : place_order_of_nonzero_constant_eq_zero) {P : Place_1 k (RatFunc k)}
    (hP : P.valuation_pow_degree_le_of_total_degree_le RatFunc.X = -1) (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  rw [h] at hP
  by_cases hc : c = 0
  · rw [hc, map_zero, Place_1.valuation_eq_exp_neg_order] at hP
    exact absurd hP (by norm_num)
  · rw [hC k (RatFunc k) P c hc] at hP
    exact absurd hP (by norm_num)

private theorem canonical_order_at_infinity (hK : interpolation_polynomial_descent_condition) (hM : intermediate_field_polynomial_condition_52) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : Place_1 k (RatFunc k)} (hP : P.valuation_pow_degree_le_of_total_degree_le RatFunc.X = -1) :
    Φ.K P = -2 := by
  have h_loc_24386 : (RatFunc.X : RatFunc k) ≠ 0 := by
    intro h
    rw [h, Place_1.valuation_eq_exp_neg_order] at hP
    exact absurd hP (by norm_num)
  have hz : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X : RatFunc k)⁻¹ = 1 := by
    rw [P.valuation_exponent_inv_3 hM h_loc_24386, hP]; rfl
  rw [hK k (RatFunc k) Φ P _ hz, Derivation.leibniz_inv, ← hx, Φ.hD, smul_eq_mul, mul_one, hx,
    P.valuation_neg hM, P.valuation_exponent_pow hM (inv_ne_zero h_loc_24386), hz]
  norm_num

private theorem canonical_order_at_finite_point (hK : interpolation_polynomial_descent_condition) (hM : intermediate_field_polynomial_condition_52) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : Place_1 k (RatFunc k)} {a : k}
    (hP : P.valuation_pow_degree_le_of_total_degree_le (RatFunc.X - algebraMap k (RatFunc k) a) = 1) : Φ.K P = 0 := by
  rw [hK k (RatFunc k) Φ P _ hP, map_sub, Derivation.map_algebraMap, sub_zero, ← hx, Φ.hD,
    P.neighborhood_condition_prod hM]
  rfl

end RationalFinsupp

theorem rational_finsupp_valuation_condition : intermediate_valuation_condition_13 := by
  intro h_arg_14038 hPl h_loc_12608 hK hM _hA hC h_arg_5585 h_arg_9145 h_le_5518 k _ _ _
  have : IsCurveFunctionField k (RatFunc k) := h_arg_14038 k
  refine ⟨this, ?_⟩
  obtain ⟨szp_100, -, ⟨Pinf, h_le_1134, huniq⟩⟩ := hPl k
  obtain ⟨D, hD⟩ := h_le_5518 k (RatFunc k) RatFunc.X (RationalFinsupp.ratfunc_variable_ne_constant_of_pole hC h_le_1134)
  let Φ : Frame k (RatFunc k) := ⟨RatFunc.X, D, hD⟩
  have h_loc_5 : Φ.K = Finsupp.single Pinf (-2) := by
    ext P
    by_cases hP : P = Pinf
    · subst hP
      rw [Finsupp.single_eq_same]
      exact RationalFinsupp.canonical_order_at_infinity hK hM Φ rfl h_le_1134
    · rw [Finsupp.single_eq_of_ne hP]
      rcases szp_100 P with ⟨a, ha⟩ | h
      · exact RationalFinsupp.canonical_order_at_finite_point hK hM Φ rfl ha
      · exact absurd (huniq P h) hP
  have h := h_loc_12608 k (RatFunc k) Φ
  rw [h_loc_5, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index rfl] at h
  omega

end w_arith.IntermediateFieldIndependence_2
