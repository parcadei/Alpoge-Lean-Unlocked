module

public import P.DirichletContinuationCondition_M05715
public import P.DirichletLFunctionNeZeroOfHalfLt_M12868
public import P.FiniteEulerProductNeZero_M74067

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

theorem dirichlet_continuation_of_rh_1 (hB : dirichlet_continuation_condition_1) (h_loc_1282 : RiemannHypothesis) :
    dirichlet_continuation := by
  intro N _ χ s hs h
  by_cases hχ : χ = 1
  · subst hχ
    exact principal_l_function_ne_zero h_loc_1282 N hs (h.resolve_left fun h' => h' rfl)
  · exact dirichlet_l_function_ne_zero_of_half_lt hB hχ hs

end com_125.InvariantPolynomialCorrespondence
