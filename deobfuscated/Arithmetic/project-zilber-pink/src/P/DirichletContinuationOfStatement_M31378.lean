import Mathlib
import P.CubicHeightOfContinuation_M97855
import P.DirichletContinuationOfStatement_M90489

namespace Deduction_1

theorem dirichlet_continuation_of_statement (h : Statement_3) : dirichlet_continuation_condition :=
  SchemeSetting_1.dirichlet_continuation_of_statement h

theorem cubic_height_of_statement (h : Statement_3) : CubicSplittingHeightData :=
  cubic_height_of_continuation (dirichlet_continuation_of_statement h) h

end Deduction_1
