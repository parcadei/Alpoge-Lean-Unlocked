module
public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

theorem multivariate_polynomial_criterion_37 : polynomial_system_condition_34 := by
  intro R σ _ g r M hl hr
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun τ _ => ?_
  rw [← map_intCast (C : R →+* MvPolynomial σ R), Fintype.prod_sum_type]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  calc _ ≤ ∑ _a : Fin g, 1 + ∑ _b : Fin r, 0 :=
        (totalDegree_mul _ _).trans <| add_le_add
          ((totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun a _ => hl _ a)
          ((totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun b _ => (hr _ b).le)
    _ = g := by simp

end w_arith.AbelianHeights_1.valuation_level_condition
