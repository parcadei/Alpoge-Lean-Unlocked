import P.AlgHomEqOfSeparablePow_M75767

namespace w_arith.is_rational_affine_slice

def integral_extension_condition_60 : Prop :=
  place_extension_condition_2 → Integral

def integral_integer_condition_1 : Prop :=
  dyadic_derivation_condition.point_transfer_valuation_condition → valuation_extension_principle_2

def integrality_condition_10 : Prop :=
  place_restriction_condition_1 → valuation_extension_principle_2 → place_fiber_condition

def integer_integrality_condition_2 : Prop :=
  Integral → place_fiber_condition → intermediate_field_hypothesis_5

def has_adic_valuation : Prop :=
  dyadic_derivation_condition.bombieri_lang_conjecture_3 → torus_place_compatibility

def integer_extension_condition : Prop :=
  extension_of_valuations_condition → analytic_polynomial_condition → place_degree_condition → torus_place_compatibility → theta_transformation_law_3

def integral_element_condition_7 : Prop :=
  dyadic_derivation_condition.global_valuation_condition → uniform_derivation_det_denominator

def has_independent_columns : Prop :=
  dyadic_derivation_condition.polynomial_bound_hypothesis → dyadic_derivation_condition.global_valuation_condition → uniform_derivation_det_denominator → polynomial_direction_condition_2

def integral_relation_condition : Prop :=
  dyadic_derivation_condition.global_valuation_condition → valued_subfield_extension → place_comparison_condition_2 → torus_place_compatibility → theta_transformation_law_3 → polynomial_direction_condition_2 → valued_subfield_restriction → derivation_height_integrality

def integer_coefficient_condition : Prop :=
  place_extension_condition_2 → valued_subfield_comparison_2

def adic_valuation_condition_2 : Prop :=
  extension_of_valuations_condition → analytic_polynomial_condition → place_degree_condition → restricted_valuation_condition

def integral_dependence_condition_1 : Prop :=
  dyadic_derivation_condition.polynomial_bound_hypothesis → dyadic_derivation_condition.global_valuation_condition → extension_of_valuations_condition → torus_place_compatibility → valued_subfield_generation

def integral_extension_condition_52 : Prop :=
  extension_of_valuations_condition → place_comparison_condition_2 → derivation_height_integrality → valued_subfield_comparison_2 → valued_subfield_compatibility → restricted_valuation_condition → valued_subfield_generation → valued_subfield_bound

structure ModelLiftingPrinciples : Prop where
  algebra_condition_8 : place_extension_condition_2
  integral : integral_extension_condition_60
  valued_field_condition_12 : place_restriction_condition_1
  dyadic_polynomial_valuation : integral_integer_condition_1
  integrality_condition_7 : integrality_condition_10
  intermediate_polynomial_condition_2 : integer_integrality_condition_2
  integral_valuation_condition_2 : extension_of_valuations_condition
  radical : analytic_polynomial_condition
  field_valuation : place_degree_condition
  valuation_extension_condition_57 : valued_subfield_extension
  valuation_bound_10 : place_comparison_condition_2
  aeval_unramified_of_derivations_eq_zero : has_adic_valuation
  theta_quartic_addition_formula : integer_extension_condition
  dyadic_ideal_valuation : integral_element_condition_7
  vertical : has_independent_columns
  field_polynomial_condition_1 : valued_subfield_restriction
  integral_integer_condition_4 : integral_relation_condition
  field_algebra_reduction : integer_coefficient_condition
  valued_field_compatibility_2 : valued_subfield_compatibility
  multiplicity : adic_valuation_condition_2
  coordinate_minor_polynomial_1 : integral_dependence_condition_1
  field_algebra_of_valuations : integral_extension_condition_52

theorem dyadic_derivation_of_model_lifting (s : ModelLiftingPrinciples)
    (number_field_valuation_condition_holds_4 : dyadic_derivation_condition.point_transfer_valuation_condition)
    (intermediate_field_polynomial_law : dyadic_derivation_condition.bombieri_lang_conjecture_3)
    (localFrame : dyadic_derivation_condition.global_valuation_condition)
    (evaluation : dyadic_derivation_condition.polynomial_bound_hypothesis) :
    Integral ∧ valued_subfield_bound ∧ place_fiber_condition ∧ intermediate_field_hypothesis_5 := by
  have algebra_condition_8 : place_extension_condition_2 :=
    s.algebra_condition_8
  have integral : Integral :=
    s.integral algebra_condition_8
  have valued_field_condition_12 : place_restriction_condition_1 :=
    s.valued_field_condition_12
  have dyadic_polynomial_valuation : valuation_extension_principle_2 :=
    s.dyadic_polynomial_valuation number_field_valuation_condition_holds_4
  have integrality_condition_7 : place_fiber_condition :=
    s.integrality_condition_7 valued_field_condition_12 dyadic_polynomial_valuation
  have intermediate_polynomial_condition_2 : intermediate_field_hypothesis_5 :=
    s.intermediate_polynomial_condition_2 integral integrality_condition_7
  have integral_valuation_condition_2 : extension_of_valuations_condition :=
    s.integral_valuation_condition_2
  have radical : analytic_polynomial_condition :=
    s.radical
  have field_valuation : place_degree_condition :=
    s.field_valuation
  have valuation_extension_condition_57 : valued_subfield_extension :=
    s.valuation_extension_condition_57
  have valuation_bound_10 : place_comparison_condition_2 :=
    s.valuation_bound_10
  have aeval_unramified_of_derivations_eq_zero : torus_place_compatibility :=
    s.aeval_unramified_of_derivations_eq_zero intermediate_field_polynomial_law
  have theta_quartic_addition_formula : theta_transformation_law_3 :=
    s.theta_quartic_addition_formula integral_valuation_condition_2 radical field_valuation aeval_unramified_of_derivations_eq_zero
  have dyadic_ideal_valuation : uniform_derivation_det_denominator :=
    s.dyadic_ideal_valuation localFrame
  have vertical : polynomial_direction_condition_2 :=
    s.vertical evaluation localFrame dyadic_ideal_valuation
  have field_polynomial_condition_1 : valued_subfield_restriction :=
    s.field_polynomial_condition_1
  have integral_integer_condition_4 : derivation_height_integrality :=
    s.integral_integer_condition_4 localFrame valuation_extension_condition_57 valuation_bound_10 aeval_unramified_of_derivations_eq_zero theta_quartic_addition_formula vertical field_polynomial_condition_1
  have field_algebra_reduction : valued_subfield_comparison_2 :=
    s.field_algebra_reduction algebra_condition_8
  have valued_field_compatibility_2 : valued_subfield_compatibility :=
    s.valued_field_compatibility_2
  have multiplicity : restricted_valuation_condition :=
    s.multiplicity integral_valuation_condition_2 radical field_valuation
  have coordinate_minor_polynomial_1 : valued_subfield_generation :=
    s.coordinate_minor_polynomial_1 evaluation localFrame integral_valuation_condition_2 aeval_unramified_of_derivations_eq_zero
  have field_algebra_of_valuations : valued_subfield_bound :=
    s.field_algebra_of_valuations integral_valuation_condition_2 valuation_bound_10 integral_integer_condition_4 field_algebra_reduction valued_field_compatibility_2 multiplicity coordinate_minor_polynomial_1
  exact ⟨integral, field_algebra_of_valuations, integrality_condition_7, intermediate_polynomial_condition_2⟩

end w_arith.is_rational_affine_slice
