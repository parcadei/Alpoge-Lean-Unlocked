module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

section

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

theorem number_field_base_criterion : intermediate_field_hypothesis_1 := by
  intro F _ _ x
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap]

end

end w_arith.V.SchemeSetting_1
