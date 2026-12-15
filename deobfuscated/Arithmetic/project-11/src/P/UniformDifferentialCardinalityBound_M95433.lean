import P.ExistsDiscriminantLogBound_M86123
import P.WeightedOrderBoundHolds_M00169
import P.EtaleSolutionOfGrowth_M04963
import P.UniformResidueBoundOfLogSum_M35315
import P.LogExpPolynomialBound_M74499
import P.FiniteLogBoundHolds_M56765
import P.SetLintegralLeMulOfSubset_M06157
import P.PolynomialAndValuationBounds_M85002
import P.PolynomialAndValuationBounds_M29792
import P.AbcInequality_M23522

namespace w_arith.PrimeSumEstimates

variable (coordinate_extensionality : prime_power_bound_condition prime_power_bound_1) (lifts : E.PrimeResidueEstimates.prime_residue_condition_10)
include coordinate_extensionality lifts

theorem uniform_differential_cardinality_bound : weighted_order_bound.uniform_cardinality_bound DifferentialHypotheses (prime_residue_bound_of_binary_bound log_count_bound) :=
  uniform_cardinality_estimate MultivariatePolynomialCoefficients.bounded_period_expansion_bound @coordinate_extensionality finite_log_bound_holds_2 ExplicitBounds_1.FinitePolynomialData.logarithmic_sum_bound_1 ExplicitBounds_1.polynomial_lifting_property.weighted_order_bound_holds
    (uniform_residue_bound_of_log_sum exists_power_bounded_log_majorant (finite_log_sum_condition_holds @lifts))

theorem abc_inequality_and_rational_abc_condition
    (inv_product_pos_and_le_inv_mul_pow : ∀ B, weighted_order_bound.uniform_cardinality_bound DifferentialHypotheses B → ∀ j, 2 ≤ j → weighted_order_bound.place_polynomial_bound_condition j (weighted_order_bound.height_error_term B j))
    (size : weighted_order_bound.finite_log_bound) (nat : weighted_order_bound.natural_inequality_of_tower_bound) (h : weighted_order_bound.finite_log_condition_6) :
    AbcStatement_1.AbcInequality_1 ∧ AbcStatement_1.rational_abc_condition_3 :=
  have above := inv_product_pos_and_le_inv_mul_pow _ (uniform_differential_cardinality_bound @coordinate_extensionality @lifts)
  ⟨abc_natural_inequality_of_tower above (log_exp_polynomial_bound size prime_residue_criterion) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_bound_of_tower above (log_exp_polynomial_bound size prime_residue_criterion) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem rational_abc_bound_of_finite_cardinality (tower_1 : finite_cardinality_condition_3) : AbcStatement_1.rational_abc_bound := fun d t F _ _ hF x h0 h1 =>
  (etale_solution_of_growth (witt_lift_polynomial_condition.growth_of_local_tests MultivariatePolynomialCoefficients.elim) (uniform_differential_cardinality_bound @coordinate_extensionality @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (tower_1 d t))
      (zero_le_one.trans (ExplicitBounds_1.one_le_field_log_bound F))))

end w_arith.PrimeSumEstimates
