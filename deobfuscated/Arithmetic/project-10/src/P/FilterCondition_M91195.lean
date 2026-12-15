module

public import P.CollapseDualNumbers_M22157
public import P.LogCardLeFiltrationValue_M37296

@[expose] public section

namespace Ari_102.PolynomialEliminationData

theorem filter_condition : finite_set_bound_condition :=
  Classical.byContradiction fun h => collapse_dual_numbers (transcendental_curve_parameter_spec.finite_condition_of_not_filter h) (transcendental_curve_parameter_spec.submodule_condition_of_not_filter h)

end Ari_102.PolynomialEliminationData
