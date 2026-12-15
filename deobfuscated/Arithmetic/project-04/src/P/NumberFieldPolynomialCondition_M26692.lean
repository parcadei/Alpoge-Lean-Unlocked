module
public import P.LeadingTermScaleBound_M38494
public import P.FiniteSetLogBound_M32997
public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion w_arith.V.EffectiveForm_1

def number_field_polynomial_condition_226 : Prop := projective_number_field_polynomial_condition → ∀ G G' : ℕ → ℕ, Lift G G' → w_arith.V.EffectiveHeightBounds.Moc_101.log_height_discriminant_estimate G →
  w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.number_field_polynomial_condition_1 G → w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.number_field_polynomial_hypothesis_2 G → number_field_degree_function_condition G'

end w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
