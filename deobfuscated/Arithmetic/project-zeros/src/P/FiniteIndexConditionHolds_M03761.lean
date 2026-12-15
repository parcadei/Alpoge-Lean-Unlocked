module

public import P.InducedFunctionCondition_M41277

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module


theorem finite_index_condition_holds_2 : finite_configuration_condition := by
  intro G _ _ V _ _ _ ρ
  have eva_108 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero eva_108
  rw [← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average,
    _root_.map_sum]

end ExtendedRiemannHypothesis_1
