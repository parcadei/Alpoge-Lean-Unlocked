import P.AevalAevalBinaryConversion_M85632
import P.AuxiliaryBoundCondition_M82312
import P.SchemeBombieriLangConjecture_M84237
import P.AbsoluteValueValuationTransfer_M60172
import P.ValuationPolynomialSpec_M92332
import P.ValuedFieldCriterion_M74520
import P.ValuationProdCoeffLtOne_M96604
import P.IsIntegralOfMemSubalgebra_M82456
import P.NumberFieldValuationOfDimensionBound_M32975
import P.AdjoinInvEqAdjoin_M35897
import P.ExistsIntegralTraceDenominator_M09985
import P.CurveIntegralityCorollary_M06321
import P.DerivationsOfTranscendenceBasis_M12838
import P.Kappa41_M86231

namespace w_arith.Deduction_1.RationalValues_1

theorem fueter_polya_reduction_holds : fueter_polya_reduction :=
  intermediate_field_condition_6 _ (w_arith.ArithmeticReduction_1.scheme_computability_and_polynomial_condition.2 w_arith.ArithmeticReduction_1.scheme_computability_and_polynomial_condition.1).2.2

theorem rational_vector_condition_holds : rational_vector_condition :=
  auxiliary_bound_condition_3 (w_arith.V.bombieri_lang_height_hypothesis.absolute_value_valuation_transfer w_arith.V.bombieri_lang_height_hypothesis.valuation_polynomial_spec w_arith.V.bombieri_lang_height_hypothesis.valued_field_criterion_3
    w_arith.V.bombieri_lang_height_hypothesis.invariant_complex_weight)

theorem local_section_differential : is_compatible_complex_structure :=
  valued_field_condition_17 rational_vector_condition_holds
    (Corollaries_1.Curves_1.absolute_value_valuation_compatible_1 Corollaries_1.Curves_1.curve_absolute_value_compatibility
      Corollaries_1.Curves_1.curve_integrality_corollary)
    Corollaries_1.Curves_1.curve_integrality_corollary (Corollaries_1.Curves_1.tower_pairing_reduction_holds Corollaries_1.Curves_1.curve_integrality_corollary)

open w_arith.Roth_1.Subspace_1 in
def subspaceConstant_1 : ℕ → ℕ → ℕ → ℕ :=
  kappa40_1 (kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1)

def sumOfTwoBounds_1 (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

theorem sum_of_two_bounds_eq (A : ℕ → ℕ → ℕ → ℕ) : sumOfTwoBounds_1 A = A 2 1 0 + A 3 1 0 := rfl

def termsConst_1 : ℕ := sumOfTwoBounds_1 subspaceConstant_1

theorem valuation_monomial_lt_comparison : fueter_polya_assertion termsConst_1 :=
  Eq.mpr (congrArg fueter_polya_assertion (sum_of_two_bounds_eq subspaceConstant_1)) (number_field_valuation_of_dimension_bound subspaceConstant_1 w_arith.Roth_1.Subspace_1.computable_packing_composition)

end w_arith.Deduction_1.RationalValues_1
