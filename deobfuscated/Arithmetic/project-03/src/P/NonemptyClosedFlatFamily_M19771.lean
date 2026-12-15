module

public import P.NonemptyClosedFlatFamily_M59042
public import P.ExistsExponentialFiniteApproximation_M84683
public import P.EvalEqHalfSupportIntegral_M03577

@[expose] public section

open Finset Filter Topology

namespace Ari_102

theorem finite_set_bound_condition.nonempty_closed_flat_family (h : finite_set_bound_condition) : Nonempty ClosedFlatFamily :=
  exists_flat_with_analytic_matrix_bounds.nonempty_closed_flat_family h.finite_bound_of_filter.energy_gap_le_perturbed_norm_sq

end Ari_102
