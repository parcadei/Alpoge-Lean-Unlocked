import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

theorem logarithmic_bound_holds_1 : recursive_bound_monotone_of_core := by
  intro exists_bihomogeneous_coordinates d b b' h
  exact ((exists_bihomogeneous_coordinates d).1.1.iterate (9 ^ 3)) h

end w_arith.FixedDegree_1
