import Statements.SharpMordellConjectureDefinitions
import P.AckermannMordellBound_M90027
import P.MordellBoundTwentyFour_M81726
import P.MordellGrowthConditionHolds_M12030
import P.MordellHeightConditionHolds_M98984

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SharpMordellConjectureProof

theorem sta_101 : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @_root_.w_arith.SmoothCurve_1.ackermann_mordell_bound) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.growth_condition_shifted_ackermann)) ∧
    ((type_of% @_root_.w_arith.SmoothCurve_1.number_field_extension_tests) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.number_field_bound_9) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.sharp_mordell_bound_holds)) ∧
    ((type_of% @_root_.w_arith.SmoothCurve_1.exists_field_model_of_saturation) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.sharp_mordell_height_condition_holds) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.number_field_base_tests) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.mordell_bound_spec)) ∧
    ((type_of% @_root_.w_arith.SmoothCurve_1.sharp_mordell_condition_holds_1) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.mordell_bound_twenty_four) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.number_field_polynomial_statement) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.number_field_pair_relation)) ∧
    ((type_of% @_root_.w_arith.SmoothCurve_1.ackermann_field_bound_1) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.sharp_mordell_bound_ack_add_five) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.height_ackermann_bounds_iff_sharp_mordell) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.canonical_ackermann_bounds_iff) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.divisor_ackermann_bounds_iff)) ∧
    ((type_of% @_root_.w_arith.SmoothCurve_1.sharp_mordell_conjecture_holds_2) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.mordell_bound_hypothesis_holds) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.sharp_mordell_condition_holds)) ∧
    ((type_of% @_root_.w_arith.SmoothCurve_1.curve_bound_of_stable_range) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.divisor_forms_iff_mordell_estimate) ∧
      (type_of% @_root_.w_arith.SmoothCurve_1.swap_compatibility_equiv)) ∧
    ((type_of% @_root_.w_arith.PolynomialLinearAlgebra_1.mordell_growth_condition_holds) ∧
      (type_of% @_root_.w_arith.PolynomialLinearAlgebra_1.mordell_height_condition_holds))) :=
  and_congr SharpMordell_2.explicit_inequalities_iff
    (and_congr SharpMordell_2.sharp_inequality_iff
    (and_congr SharpMordell_2.comparisons_iff
    (and_congr SharpMordell_2.explicit_constants_form_iff
    (and_congr SharpMordell_2.ackermann_bounds_iff_sharp_mordell_conditions
    (and_congr SharpMordell_2.auxiliary_inequalities_iff
    (and_congr SharpMordell_2.families_iff
    SharpMordell_2.rings_iff))))))

theorem statement_proved_2 : SharpMordellConjecture.Statement :=
  sta_101.mpr ⟨⟨@_root_.w_arith.SmoothCurve_1.ackermann_mordell_bound, @_root_.w_arith.SmoothCurve_1.growth_condition_shifted_ackermann⟩,
    ⟨@_root_.w_arith.SmoothCurve_1.number_field_extension_tests, @_root_.w_arith.SmoothCurve_1.number_field_bound_9, @_root_.w_arith.SmoothCurve_1.sharp_mordell_bound_holds⟩,
    ⟨@_root_.w_arith.SmoothCurve_1.exists_field_model_of_saturation, @_root_.w_arith.SmoothCurve_1.sharp_mordell_height_condition_holds, @_root_.w_arith.SmoothCurve_1.number_field_base_tests, @_root_.w_arith.SmoothCurve_1.mordell_bound_spec⟩,
    ⟨@_root_.w_arith.SmoothCurve_1.sharp_mordell_condition_holds_1, @_root_.w_arith.SmoothCurve_1.mordell_bound_twenty_four, @_root_.w_arith.SmoothCurve_1.number_field_polynomial_statement, @_root_.w_arith.SmoothCurve_1.number_field_pair_relation⟩,
    ⟨@_root_.w_arith.SmoothCurve_1.ackermann_field_bound_1, @_root_.w_arith.SmoothCurve_1.sharp_mordell_bound_ack_add_five, @_root_.w_arith.SmoothCurve_1.height_ackermann_bounds_iff_sharp_mordell, @_root_.w_arith.SmoothCurve_1.canonical_ackermann_bounds_iff, @_root_.w_arith.SmoothCurve_1.divisor_ackermann_bounds_iff⟩,
    ⟨@_root_.w_arith.SmoothCurve_1.sharp_mordell_conjecture_holds_2, @_root_.w_arith.SmoothCurve_1.mordell_bound_hypothesis_holds, @_root_.w_arith.SmoothCurve_1.sharp_mordell_condition_holds⟩,
    ⟨@_root_.w_arith.SmoothCurve_1.curve_bound_of_stable_range, @_root_.w_arith.SmoothCurve_1.divisor_forms_iff_mordell_estimate, @_root_.w_arith.SmoothCurve_1.swap_compatibility_equiv⟩,
    ⟨@_root_.w_arith.PolynomialLinearAlgebra_1.mordell_growth_condition_holds, @_root_.w_arith.PolynomialLinearAlgebra_1.mordell_height_condition_holds⟩⟩

end SharpMordellConjectureProof
