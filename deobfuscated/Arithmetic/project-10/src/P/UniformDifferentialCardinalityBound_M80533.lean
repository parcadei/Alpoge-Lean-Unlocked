import P.LogarithmicSumBound_M25515
import P.WeightedOrderBoundHolds_M12705
import P.FiniteLogBoundHolds_M03005
import P.SetLintegralLeMulOfSubset_M84427
import P.SpecialLinearLogScaleBound_M00914
import P.PolynomialAndValuationBounds_M85002
import P.PolynomialAndValuationBounds_M29792
import P.LogarithmicBoundConditionHolds_M61177
import P.RealLogEstimateCondition_M97658

namespace w_arith.weighted_order_bound

theorem uniform_differential_cardinality_bound : uniform_cardinality_bound DifferentialHypotheses prime_residue_bound_of_binary_bound :=
  weighted_order_bound_holds _ (logarithmic_sum_bound_1 MultivariatePolynomialCoefficients.bounded_period_expansion_bound _ (finite_log_bound_holds_2 (triple_place_condition.generator_index Variants_1.ResidueBasisLifts.logarithmic_bound_condition_holds)))

theorem abc_consequences (inv_product_pos_and_le_inv_mul_pow : ∀ j, 2 ≤ j → place_polynomial_bound_condition j (height_error_term prime_residue_bound_of_binary_bound j)) (size : finite_log_bound) (nat : natural_inequality_of_tower_bound)
    (h : finite_log_condition_6) : AbcStatement_1.real_log_estimate_condition ∧ AbcStatement_1.log_growth_condition_1 :=
  ⟨abc_natural_inequality_of_tower inv_product_pos_and_le_inv_mul_pow (log_exp_polynomial_bound size) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_bound_of_tower inv_product_pos_and_le_inv_mul_pow (log_exp_polynomial_bound size) h a b c ha hb hab e hc (by simpa using hl)⟩

end w_arith.weighted_order_bound
