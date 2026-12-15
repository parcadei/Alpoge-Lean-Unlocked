module
public import P.NumberFieldCoordinateConditions_M89084
public import P.EtaleCoordinateChart_M09024
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.LogHeightLinearFamily_M41196

@[expose] public section

namespace w_arith.Deduction_1.RationalValues_1

def fibonacci_factor_condition : Prop := ∀ G : ℕ → ℕ, w_arith.V.SchemeSetting_1.bombieri_lang_growth G → fueter_polya_reduction

def fibonacci_growth_condition : Prop := w_arith.V.bombieri_lang_height_hypothesis.absolute_value_bound_condition_2 → rational_vector_condition

def reduction_at_place_of_model_hypotheses : Prop := rational_vector_condition → Corollaries_1.Curves_1.valuation_absolute_value_comparison_1 → Corollaries_1.Curves_1.dedekind_extension_property →
  Corollaries_1.Curves_1.reduced_period_basis_and_differential_laws → is_compatible_complex_structure

def uniform_growth_of_height_and_specialization : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, w_arith.Roth_1.Subspace_1.uniform_independence_bound A → fueter_polya_assertion (A 2 1 0 + A 3 1 0)

end w_arith.Deduction_1.RationalValues_1
