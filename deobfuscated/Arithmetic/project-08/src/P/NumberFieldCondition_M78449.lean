module
public import P.PolynomialFieldCondition_M73354
public import P.LogHeightLeSumOfFirstEqOne_M09773
public import P.NumberFieldExtensionCondition_M89204

@[expose] public section

namespace w_arith.V.Bounded_1

open AbcStatement_1 NumberField Height Module

def number_field_condition_33 : Prop :=
  ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {z : F | logHeight₁ z ≤ B}.Finite ∧ {z : F | logHeight₁ z ≤ B}.ncard ≤ k

def number_field_extension_condition_140 : Prop :=
  polynomial_field_condition_13 → polynomial_field_condition_14 → polynomial_extension_condition_4 → polynomial_descent_condition_22 → polynomial_extension_condition_46 → number_field_descent_condition_26 → intermediate_field_hypothesis_2 →
    number_field_condition_33 → parameter_fiber_height_bound_condition → number_field_extension_condition_112

end w_arith.V.Bounded_1
