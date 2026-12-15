import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

theorem number_field_logarithmic_estimate_1 : recursive_bound_extensive_of_core := by
  intro exists_bihomogeneous_coordinates d b
  have h := ((exists_bihomogeneous_coordinates d).2.2 (power_growth_bound d) (exists_bihomogeneous_coordinates d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end w_arith.FixedDegree_1
