module

public import P.DirichletContinuationOfRh_M22489
public import P.DirichletContinuationOfRhAux_M80070

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

theorem dirichlet_continuation_of_rh (hB : dirichlet_continuation_condition_1) (h_loc_1282 : RiemannHypothesis) :
    dirichlet_continuation_condition :=
  dirichlet_continuation_of_rh_aux (dirichlet_continuation_of_rh_1 hB h_loc_1282) h_loc_1282

end com_125.InvariantPolynomialCorrespondence
