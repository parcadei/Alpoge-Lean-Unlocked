import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem valuation_submodule_algebra_criterion : intermediate_field_valuation_hypothesis_3 := by
  intro hM hA hC k F _ _ _ _ E f
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact Or.inl rfl
    | add x y _ _ hx hy => intro P; exact hA k F P _ x y (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      rw [Algebra.smul_def]
      by_cases hc : c = 0
      · left; simp [hc]
      · rcases hx P with h | h
        · left; simp [h]
        · right; rw [P.valuation_mul_constant hM hC hc]; exact h
  · intro h
    exact Submodule.subset_span h

end w_arith.IntermediateFieldIndependence_2
