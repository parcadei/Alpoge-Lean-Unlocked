module
public import P.LeadingTermScaleBound_M38494

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion

def derivation_scalar_integrality_of_leading_bounds : Prop := ∀ (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ), 0 < ε → 1 ≤ e → 0 ≤ C →
  (∀ lead, S.valid_leading_assignment lead → leading_term_scale_bound S lead d ε e C) → w_arith.V.number_field_polynomial_relation_1.derivation_scalar_integrality S d ε e C

end w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1
