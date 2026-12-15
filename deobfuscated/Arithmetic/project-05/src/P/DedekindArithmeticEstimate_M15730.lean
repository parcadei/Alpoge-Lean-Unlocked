module

public import P.IntegralPolynomialSystemCondition_M61311

@[expose] public section

namespace Corollaries_1

theorem dedekind_arithmetic_estimate_3 : dedekind_height_condition_15 := by
  intro h_loc_2391 htail n F hF k hk
  exact h_loc_2391 n F k hk (htail n F hF)

end Corollaries_1
