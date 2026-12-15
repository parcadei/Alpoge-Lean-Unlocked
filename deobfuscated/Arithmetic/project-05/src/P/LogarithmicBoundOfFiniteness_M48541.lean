import P.CountingScaleEstimate_M70962
import P.CountingScaleBoundsOfCardBounds_M68244
import P.FiniteSetLogBound_M62387

namespace w_arith.ConstantTuple_1.Sized_1

theorem logarithmic_bound_of_finiteness (h : counting_scale_bounds_of_card_bounds) : Tow_100.logarithmic_sum_bound := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := polynomial_size_bounds_of_nat a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine counting_scale_estimate (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (CompatibleLevelOperators ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end w_arith.ConstantTuple_1.Sized_1
