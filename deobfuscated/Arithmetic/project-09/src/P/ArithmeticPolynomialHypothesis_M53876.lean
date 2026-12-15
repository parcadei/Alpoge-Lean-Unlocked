module
public import P.DerivationScalarIntegralityOfLeadingBo_M21582
public import P.Bounded_M51105
public import P.NumberFieldPolynomialRelation_M67750

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion w_arith.V.EffectiveForm_1

def arithmetic_polynomial_hypothesis_3 : Prop := derivation_scalar_integrality_of_leading_bounds → ∀ (G : ℕ → ℕ) (d : ℕ), Num_100 G → number_field_degree_function_condition G →
  degree_bound_condition_3 d (fun n => G (n + d)) (fun n => G (n + d))

end w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
