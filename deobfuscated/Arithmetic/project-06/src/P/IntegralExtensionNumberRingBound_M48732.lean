import P.PolynomialCostLeIterate_M48804
import P.PackingBoundLePowTwo_M91724
import P.AbsoluteValueExtensionConditionHolds_M34354
import P.ExistsSiegelCombinationMatrix_M67242
import P.ArithmeticTupleBoundMono_M27481
import P.CoefficientHeightMonomialLe_M81379
import P.ExistsBoundedCounterexampleCondition_M40339
import P.IntegralPolynomialModel_M14158
import P.PolynomialFinsetBound_M86174
import P.LocalTaylorCongruence_M54134
import P.IntegralExtensionReductionHolds_M09593
import P.NormCoeffProdSubLe_M13555
import P.NatPowLePowOfLe_M39201
import P.SharpInequalityAllDegrees_M66801

namespace w_arith.One
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1

theorem matrix_choice_of_model (model : siegel_generator_step_growth_transfer) : MatrixChoicePrinciples :=
  ⟨exists_small_separating_set, matrix_field_criterion_3, polynomial_height_condition_holds_13, absolute_value_extension_condition_holds_1, model, uniform_height_condition_holds⟩

open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 in
theorem integral_extension_number_ring_bound : is_number_ring_bound polynomial_relation_condition_1.integral_extension_bound_5 := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  polynomial_relation_condition_1.rational_shadow_step polynomial_growth_principle_1 integral_extension_condition_holds_2 integral_polynomial_model polynomial_finset_bound local_taylor_congruence_1
    (integral_polynomial_model_condition_1 integral_extension_condition_holds_2 (integral_extension_reduction_holds integral_polynomial_model)) (fun _ => le_rfl) S hd hX hdb hrel

theorem sharp_inequality_of_siegel_generator_step (step : SiegelGeneratorStep) : AbcStatement_1.SharpInequalityAllDegrees_1 := fun d n F _ _ hF x h0 h1 =>
  (polynomial_relation_of_witt_and_dedekind integral_extension_number_ring_bound exists_symplectic_action_with_shift.IntegralPolynomialModel_1.height_lt_log_bound exists_symplectic_action_with_shift.IntegralPolynomialModel_1.dedekind_norm_condition_holds_2
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (logarithmic_polynomial_criterion d n)))

theorem sharp_inequality_iff_polynomial_condition : AbcStatement_1.SharpInequalityAllDegrees_1 ↔ AbcStatement_1.polynomial_specialization_condition_8 := Iff.rfl

end w_arith.One
