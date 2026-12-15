module

public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry ProperIntegralSchemeData

theorem intermediate_field_geometric_criterion : number_field_descent_condition_6 := by
  intro _ h_arg_8628 h_loc_3995 k _ _ V x hx c y hy
  obtain ⟨h, hgen⟩ := h_arg_8628 k V x hx c y hy
  refine ⟨h, fun ω ⟨T, e, a, hω⟩ => ?_⟩
  obtain ⟨s, hs⟩ := h_loc_3995 k V.K (V.X.presheaf.stalk x) V.dim (fun i => y (Fin.cast h.symm i))
    hgen T e a
  exact ⟨s, hω.trans hs⟩

end w_arith.V.SchemeSetting_1
