module
public import P.ThetaCoordinatePair_M33885

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem number_field_intermediate_property : theta_intermediate_field_descent_condition := by
  intro log_height_rat_cast_le_1 hdesc g
  obtain ⟨M₀, h_loc_3537, h⟩ := log_height_rat_cast_le_1 g
  refine ⟨M₀, h_loc_3537, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, local_valuation_transfer_of_variable_family, z, h_mem_1702, h_loc_23649⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', h_arg_13164, h_inj_92, hA', hB', h_loc_7666, h_arg_8968⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB local_valuation_transfer_of_variable_family z h_mem_1702 h_loc_23649
  exact ⟨A', B', d, e, h_arg_13164, h_inj_92, hA', hB', h_loc_7666, z, h_arg_8968, h_loc_23649⟩

end w_arith.AbelianHeights_1
