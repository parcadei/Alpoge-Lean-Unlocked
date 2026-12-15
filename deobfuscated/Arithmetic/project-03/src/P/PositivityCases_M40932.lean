import P.PositivityCasesOfEffectiveThreshold_M19548
import P.EffectiveSignThresholdOfBounds_M05302
import P.ExpNatLeThreePow_M53760
import P.PrimrecPow_M38139
import P.PositivityBoundMul_M51448
import P.SignThresholdCombination_M74638
import P.PrimrecNatPow_M59894

namespace w_arith.Roth_1.Positivity_1

theorem positivity_cases :
    ClassFormExists_1 ∧ ClassFormCount_1 ∧ SignThresholdEffective_1 ∧ PositivityStableOrOscillating_1 ∧
      PositivitySimpleDominant_1 ∧ PositivityTame_1 ∧ PositivityOrderFive_1 :=
  have h_loc_23090 : skolem_positivity_criterion_3 := skolem_positivity_condition_holds skolem_positivity_property_holds finite_polynomial_principle
  have h_loc_24298 : SignThresholdEffective_1 := effective_sign_threshold_of_bounds h_loc_23090 extension_bound_computable_1
  have h_loc_11430 : skolem_positivity_condition_1 := computable_of_sign_threshold skolem_positivity_property_holds h_loc_23090 extension_bound_computable_1 h_loc_24298
  positivity_cases_of_effective_threshold h_loc_24298 effective_polynomial_finset h_loc_11430 (computable_of_finite_type h_loc_24298 h_loc_11430 effective_number_field_polynomial)

theorem class_form_exists : ClassFormExists_1 := positivity_cases.1

theorem class_form_count : ClassFormCount_1 := positivity_cases.2.1

theorem sign_threshold_effective : SignThresholdEffective_1 := positivity_cases.2.2.1

theorem positivity_stable_or_oscillating : PositivityStableOrOscillating_1 := positivity_cases.2.2.2.1

theorem positivity_simple_dominant : PositivitySimpleDominant_1 := positivity_cases.2.2.2.2.1

theorem positivity_tame : PositivityTame_1 := positivity_cases.2.2.2.2.2.1

theorem positivity_order_five : PositivityOrderFive_1 := positivity_cases.2.2.2.2.2.2

end w_arith.Roth_1.Positivity_1
