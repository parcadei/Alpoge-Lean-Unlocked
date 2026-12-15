import Mathlib
import P.DirichletContinuationOfStatement_M31378
import P.StatementOfZetaCondition_M39250
import P.DedekindZetaCondition_M87040

namespace Deduction_1

theorem statement_of_zeta_condition (h : com_125.dedekind_zeta_condition_1) : Statement_3 :=
  SchemeSetting_1.statement_of_zeta_condition erh_dirichlet_series_condition_1 h

theorem cubic_splitting_height_of_zeta (h : com_125.dedekind_zeta_condition_1) : CubicSplittingHeightData :=
  cubic_height_of_statement (statement_of_zeta_condition h)

end Deduction_1
