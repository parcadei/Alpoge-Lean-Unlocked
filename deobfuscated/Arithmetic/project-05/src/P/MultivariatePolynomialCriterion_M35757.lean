module
public import P.IdealHeightCondition_M68782

public section

namespace Corollaries_1

theorem multivariate_polynomial_criterion_53 : multivariate_degree_condition_3 := by
  intro h_loc_2391 h_arg_3994 htail f hf k hk
  exact (h_arg_3994 f).2 k (by omega) (h_loc_2391 1 _ k hk ((h_arg_3994 f).1 (htail f hf)))

end Corollaries_1
