module
public import P.UniformCoordinateCondition_M46431

@[expose] public section

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

theorem continuous_polynomial_coordinates_2 : continuous_polynomial_condition_8 := by
  intro hdesc g M hM h τ hτ I b hb hW
  obtain ⟨A, B, d, e, hA, hB, local_valuation_transfer_of_variable_family, z, h_mem_1702, h_loc_23649⟩ := h τ hτ I b hb hW
  obtain ⟨A', B', h_arg_13164, h_inj_92, hA', hB', h_loc_7666, h_arg_8968⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB local_valuation_transfer_of_variable_family z h_mem_1702 h_loc_23649
  exact ⟨A', B', d, e, h_arg_13164, h_inj_92, hA', hB', h_loc_7666, z, h_arg_8968, h_loc_23649⟩

end w_arith.AbelianHeights_1
