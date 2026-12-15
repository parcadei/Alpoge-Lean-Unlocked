import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.ValuedPolynomialExtensions_4

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped Classical

theorem place_aeval {k L : Type} [Field k] [Field L] [Algebra k L] [IsCurveFunctionField k L] (hC : Bou_101)
    (P : Place_1 k L) {t : L} {c : k} (ht : P.finrank_le_sum_local_contributions 1 (t - algebraMap k L c)) (p : k[X]) :
    P.val (aeval t p) = p.eval c := by
  have exc_101 : P.finrank_le_sum_local_contributions 0 t := by
    have h2 : t = (t - algebraMap k L c) + algebraMap k L c := by ring
    rw [h2]
    exact hC.to_add_valuation_1 k L P 0 _ _ (P.place_order_antitone (by norm_num) ht) (P.constant_regular_at_place hC.field_algebra_condition c)
  have hq : ∀ q : k[X], P.finrank_le_sum_local_contributions 0 (aeval t q) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simpa using P.constant_regular_at_place hC.field_algebra_condition a
    | add p q hp hq => simpa using hC.to_add_valuation_1 k L P 0 _ _ hp hq
    | monomial n a h =>
      have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h exc_101
      simpa [pow_succ, mul_assoc] using this
  apply P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
  have hp : p = C (p.eval c) + (X - C c) * (p /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  have he : aeval t p - algebraMap k L (p.eval c) =
      (t - algebraMap k L c) * aeval t (p /ₘ (X - C c)) := by
    conv_lhs => rw [hp]
    simp
  rw [he]
  simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ht (hq _)

end w_arith.ValuedFieldExtensions_5.Val.ValuedPolynomialExtensions_4
