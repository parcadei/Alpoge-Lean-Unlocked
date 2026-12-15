import P.TrivialPolynomialReduction_M00775
import P.PolynomialDegreeConditionHolds_M40608
import P.PolynomialDegreeConditionHolds_M60974

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

theorem polynomial_specialization_theorem_1 : reduction_polynomial_generation_condition := by
  intro hc l
  have hpc : E.ValuationOperatorBounds.joint_weight_filtration_nontrivial (E.ValuationOperatorBounds.isa_101 + 2) (E.ValuationOperatorBounds.level_bound l) l :=
    E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_coefficient_condition_holds_5 _ _ _ (E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_degree_condition_holds_5 2 3 _ _ _ (E.ValuationOperatorBounds.InseparableResidueComparison.height_bound_succ_pow_genus_succ 2 4 E.ValuationOperatorBounds.bounded_constant E.ValuationOperatorBounds.tot_100
      (by norm_num [E.ValuationOperatorBounds.bounded_constant]) (by norm_num [E.ValuationOperatorBounds.bounded_constant, E.ValuationOperatorBounds.tot_100]) l))
  refine hc (E.ValuationOperatorBounds.isa_101 + 2) (E.ValuationOperatorBounds.level_bound l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end w_arith.MultivariatePolynomialCoefficients
