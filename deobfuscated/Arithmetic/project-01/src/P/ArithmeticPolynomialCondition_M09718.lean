module
public import P.PolynomialArithmeticConstraint_M38771

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem arithmetic_polynomial_condition_83 : number_field_polynomial_hypothesis_8 := by
  intro h_loc_21157 g
  refine ⟨2, two_pos, fun M hM polynomial_degree_bound_of_dimension_and_order τ hτ h_loc_22327 => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    h_loc_21157 g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM polynomial_degree_bound_of_dimension_and_order hτ
  exact hc' (congrFun h_loc_22327 c')

end w_arith.AbelianHeights_1
