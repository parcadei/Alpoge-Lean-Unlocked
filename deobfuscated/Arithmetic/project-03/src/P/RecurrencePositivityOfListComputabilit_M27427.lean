module
public import P.ExistsNumberFieldRecurrenceModel_M76481
public import P.ListRecurrence_M43655

public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

theorem recurrence_positivity_of_list_computability (h_loc_11811 : skolem_condition) (h_arg_9445 : skolem_positivity_condition_5) :
    computable_positivity_of_simple_recurrence := by
  intro hA C h_loc_4856 hC
  obtain ⟨_, N', _, hN', _, hfin⟩ := h_loc_11811 hA C h_loc_4856 hC
  exact h_arg_9445 N' hN' hfin

end w_arith.Roth_1.Subspace_1
