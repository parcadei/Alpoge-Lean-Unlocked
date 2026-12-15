module
public import P.PlaneModel_M52733

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion

theorem intermediate_number_field_bound : number_field_extension_condition_65 := by
  intro h_arg_14038 h_loc_10044 F K _ _ _ hK t ht Z
  have h_mem_1423 : Corollaries_1.Curves_1.poi_100 F K = stable_lift_count_estimate F K := rfl
  rw [h_mem_1423]
  exact h_loc_10044 F K (h_arg_14038 F K hK) t _ ht le_rfl Z

end w_arith.tower_pairing_criterion
