module
public import P.FieldCompatibilityCondition_M34928
public import P.Jump_M35996
public import P.NumberFieldPolynomialConditionOfLift_M26454

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem field_condition_12 : field_basis_condition_1 := fun G hG _ G' hG' =>
  GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift_2 G G' (theta_locus_at.lift (i := 7) ⟨hG, hG'⟩)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
