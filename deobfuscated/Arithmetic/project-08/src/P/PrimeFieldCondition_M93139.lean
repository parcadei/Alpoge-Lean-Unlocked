module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M98485
public import P.WittCoordinateLift_M07304
public import P.MatrixDeterminantCondition_M94055
public import P.AnalyticCoordinateData_M99312

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Core


def local_arithmetic_of_indexed_substitution : Prop := indexed_substitution_condition → arithmetic_local_condition_2

def prime_field_condition_5 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_lift_polynomial_condition p K) → arithmetic_local_condition_2 → arithmetic_dedekind_domain_condition

def prime_field_condition_13 : Prop := arithmetic_dedekind_domain_condition → AbcStatement_1.abc_field_inequality

end w_arith.exists_symplectic_action_with_shift.Core
