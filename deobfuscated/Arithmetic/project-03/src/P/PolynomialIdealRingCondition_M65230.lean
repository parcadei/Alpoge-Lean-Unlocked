module

public import P.IdealElementCondition_M95163

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

theorem polynomial_ideal_ring_condition : mem_radical_of_ideal_element_condition := by
  rintro A _ J x ⟨p, hm, hc, he⟩
  refine ⟨p.natDegree, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at he
  rw [eq_neg_of_add_eq_zero_right he]
  refine J.neg_mem (J.sum_mem fun i hi => J.mul_mem_right _ ?_)
  exact Ideal.pow_le_self (by simp at hi; omega) (hc i)

end w_arith.AbelianHeights_1.dedekind_fiber
