import P.ExistsSIntegerToValuationSubring_M63483

namespace w_arith.RelativeForm_1

theorem arithmetic_polynomial_condition_holds_5 : s_integer_polynomial_condition := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C dif_105 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C dif_105).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C dif_105).2 w fun a l => hw a (f l)

end w_arith.RelativeForm_1
