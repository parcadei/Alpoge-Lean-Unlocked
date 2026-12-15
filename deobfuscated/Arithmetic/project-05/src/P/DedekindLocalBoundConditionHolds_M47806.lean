module
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

namespace Corollaries_1

theorem dedekind_local_bound_condition_holds : dedekind_local_bound_condition := fun _ _ _ x =>
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end Corollaries_1
