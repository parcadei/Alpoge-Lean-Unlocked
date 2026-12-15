import P.DegreeComplexityOfPolynomialCondition_M17180
import P.PolynomialLifting_M06993
import P.SupportExponentBoundOfLifting_M53563
import P.PrimeFinsuppCondition_M32179
import P.PolynomialBoundOfSupport_M13051
import P.UnivariateReduction_M40076
import P.WittCoefficientConditionOfVariables_M22014
import P.IndexLeOfValuationDomination_M07435
import P.ComputabilityConditionHolds_M81174
import P.PrimrecPolynomialDegreeBound_M28580
import P.PolynomialDegreeConditionHolds_M40608
import P.PolynomialDegreeConditionHolds_M60974
import P.GhostComponentSupportIdentity_M67024

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

theorem computable_polynomial_degree_estimate (q : ℕ) : prime_sequence_growth q (polynomial_size_bound_add_three q) (pow_four_half_size_sub_one q) (polynomial_complexity_bound_9 q) :=
  degree_complexity_of_polynomial_condition (polynomial_bound_of_support (support_exponent_bound_of_lifting polynomial_lifting_1) prime_finsupp_condition) (generator_condition_of_univariate_reduction univariate_reduction_2 polynomial_vanishing_condition_holds_1)
    (fun q l => w_arith.E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_degree_condition_holds_5 2 q _ _ l
      (w_arith.E.ValuationOperatorBounds.InseparableResidueComparison.height_bound_succ_pow_genus_succ 2 (q + 1) (add_four q) (polynomial_degree_growth_bound_1 q) (computability_condition_holds_2 q).1 (computability_condition_holds_2 q).2 l))
    (fun S N => w_arith.E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_action_condition_holds S N) q

theorem computable_polynomial_degree_bound_2 (q : ℕ) : Computable (pow_four_half_size_sub_one q) := (pair_computable q).1

theorem computable_complexity_bound (q : ℕ) : Computable (polynomial_complexity_bound_9 q) := (pair_computable q).2

theorem computable_ternary_polynomial_bounds :
    Computable (pow_four_half_size_sub_one 3) ∧ Computable (polynomial_complexity_bound_9 3) ∧ prime_sequence_growth 3 (polynomial_size_bound_add_three 3) (pow_four_half_size_sub_one 3) (polynomial_complexity_bound_9 3) :=
  ⟨computable_polynomial_degree_bound_2 3, computable_complexity_bound 3, computable_polynomial_degree_estimate 3⟩

end w_arith.ridout_form_condition.ValuationOperatorBounds
