import P.CoreBoundLeTower_M38076
import P.ResidueBoundLeTower_M10574
import P.CoreArithmeticCriterion_M49378
import P.ModelHeightBound_M58309
import P.CompatibilityHolds_M10387
import P.ComplexityLowerBound_M82043
import P.ParameterBoundEq_M97405
import P.LogBoundAddNonneg_M93507
import P.FiniteTypeArithmeticCondition_M91087
import P.ParameterBoundEq_M15076
import P.FilteredModelLiftMono_M67861
import P.FinitePolynomialEstimate_M57833
import P.EtaleSolutionTowerBound_M19473

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition

theorem polynomial_complexity_le_tower {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    matrix_block_bound combined_polynomial_bound_1 E.constantZero_1 blockSize_1 (ValuationOperatorBounds.polynomial_size_bound_add_three q) (ValuationOperatorBounds.pow_four_half_size_sub_one q) (ValuationOperatorBounds.polynomial_complexity_bound_9 q) d q t ≤
      AbcStatement_1.tower_1 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) :=
  core_bound_le_tower core_arithmetic_criterion model_height_bound compatibility_holds natural_bound_criterion arithmetic_condition_holds_1 hq d t

theorem prime_ideal_bound_of_tower_1 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    prime_ideal_bound_condition_2 d q (1 / (t + 1)) (AbcStatement_1.tower_1 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  prime_ideal_bound_of_tower core_arithmetic_criterion model_height_bound compatibility_holds natural_bound_criterion arithmetic_condition_holds_1 number_field_existence hq d t (ValuationOperatorBounds.prime_ideal_bound_of_three_le hq d t)

theorem tower_growth_estimate {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    prime_ideal_bound_condition_2 d q (1 / (t + 1)) (AbcStatement_1.tower_1 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  prime_ideal_bound_of_uniform_card core_arithmetic_criterion model_height_bound compatibility_holds arithmetic_condition_holds_1 number_field_existence finite_type_arithmetic_condition fourth_power_bound_holds natural_compatibility
    (Tow_100.uniform_differential_cardinality_bound ConstantTuple_1.Sized_1.logarithmic_sum_bound_1 Tow_100.weighted_order_bound_holds Tow_100.embedding_subfield) hq d t

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
