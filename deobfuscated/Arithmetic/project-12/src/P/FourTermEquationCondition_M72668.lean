import P.GradedOperatorExpansion_M88889

namespace w_arith.ValueGroupArithmetic
open w_arith.BaseValGeom

def four_term_equation_condition_2 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (a : Fin 4 → L), IsCurveFunctionField ℂ L → prime_matrix_condition_of_siegel_geometry ℂ L ≤ 1 →
  a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → (¬ ∃ (g : L) (c : Fin 4 → ℂ), ∀ i, a i = algebraMap ℂ L (c i) * g) →
  a 0 ^ 8 = a 1 ^ 8 ∨ a 0 ^ 8 = a 2 ^ 8 ∨ a 0 ^ 8 + a 3 ^ 8 = 0 ∨ field_tower_principle_1 (valuation_monomial_lt_comparison a)

def four_term_condition : Prop := fueter_polya_condition → residue_basis_lifts_at_two_condition → ExtValProp.wronskian_product_span_inclusion → ExtValProp.valuation_extension_condition_4 → regular_derivation_fiberwise_tower_principle → four_term_equation_condition_2

end w_arith.ValueGroupArithmetic
