module
public import P.NumberFieldFinsetEstimate_M99377
public import P.ExistsFiniteSupportPartition_M89400
public import P.NumberFieldFinsetReduction_M20412

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open valuation_criterion_reduction

theorem valuation_reduction_criterion : valuation_criterion_reduction := fun _ hW hU hS =>
  ⟨fun h =>
    ⟨number_field_finset_estimate_2 hW hU hS h, number_field_finset_reduction_1 hW hU hS h⟩,
    number_field_finset_reduction⟩

end w_arith.MonotoneChainCompleteness
