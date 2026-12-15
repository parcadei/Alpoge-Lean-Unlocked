module
public import P.IntegerIntegralCondition_M85453

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

theorem integral_integer_criterion_2 : integral_bound_condition_1 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end w_arith.AbelianHeights_1.dedekind_fiber
