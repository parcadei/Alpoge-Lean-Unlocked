module
public import P.NumberFieldReductionOfLocalCongruence_M99262
public import P.BivariateTotalDegreeMapLe_M12010
public import P.DifferentialExactness_M49865
public import P.CoeffEqIffTruncateEq_M89633
public import P.DifferentialExactnessCriterion_M33854
public import P.ShiftedDifferentialExactness_M19478
public import P.PowCoeffZero_M23004
public import P.FinrankMonomialSpanLe_M15438

@[expose] public section

namespace w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.DifferentialExactness

theorem intermediate_field_of_taylor_congruence
    (witt_auxiliary_polynomial_of_char_p : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_lift_polynomial_condition p K)
    (family : local_taylor_congruence.exists_filtered_scaled_etale_chart) : intermediate_field_hypothesis :=
  number_field_reduction_of_local_congruence (fun p _ => prime_char_polynomial_relation p _ (witt_auxiliary_polynomial_of_char_p p _) (differential_exactness_criterion p _ differential_exactness)
    (shifted_differential_exactness p _ (ideal_norm_character p) differential_exactness) (differential_exactness_condition p _ (ideal_norm_character p) differential_exactness) (polynomial_criterion_over_field _)) family

end w_arith.V.ArithmeticReduction
