import P.TraceCondition_M42898
import P.DedekindExtensionCondition_M60708
import P.PrimitiveRecursiveConditionHolds_M37572
import P.ComputableBlockSizeOfPrimitiveRecursio_M69720

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith w_arith.E w_arith.translated_modular_norm

theorem log_bound_of_dedekind_conditions (hH : abc_height_div_eq_log_of_coprime) (hV : dedekind_extension_condition_39) (hI : rat_prime_abs_norm_injective) (hN : dedekind_extension_property_3) (hQ : dedekind_residue_condition_3) : natural_inequality_of_tower_bound :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem computable_coordinate_reduction (hD : weighted_residue_sum_error_bound ConstantFamily_1.comparisonConstantDiagonal_1) (hP : packing_function_condition_1 auxiliaryConstant_1) (h₁ : constant_m_growth_of_packing) (h₂ : packing_polynomial_conjecture) (h₃ : finsupp_integer_weight_compatibility)
    (hO : block_size_condition blockSize_1) (hF : is_field_bound F.ideal_complexity_bound) (hA : number_field_polynomial_condition_17) (hc : computability_hypothesis)
    (witt_polynomial_substitution : trace_condition) (xC : uniform_bound_statement) (cm : Computable ValuationOperatorBounds.level_bound) (arithmetic_analytic_parametrization_base_change : Computable ValuationOperatorBounds.auxiliary_scale)
    (hH : abc_height_div_eq_log_of_coprime) (hV : dedekind_extension_condition_39) (hI : rat_prime_abs_norm_injective) (hN : dedekind_extension_property_3) (hQ : dedekind_residue_condition_3) :
    AbcStatement_1.rational_abc_inequality_4 ∧ AbcStatement_1.computable_natural_inequality_threshold ∧ AbcStatement_1.exists_computable_etale_solution_bound :=
  have h := abc_of_valuation_operator_bounds hD hP h₁ h₂ h₃ hO hF hA hc witt_polynomial_substitution xC (computable_block_size_of_primitive_recursion primitive_recursive_condition_holds primitive_recursion_condition_holds)
    (computable_arithmetic_condition primitive_recursive_condition_holds primitive_recursion_condition_holds) cm arithmetic_analytic_parametrization_base_change (log_bound_of_dedekind_conditions hH hV hI hN hQ)
  ⟨h.1, h.2, computable_abc_implication h.1⟩

end w_arith.E.MultiplicativeMajorantFamily
