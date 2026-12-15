module
public import P.UniformGrowthOfHeightAndSpecialization_M66073

@[expose] public section

namespace w_arith.Deduction_1.RationalValues_1

theorem auxiliary_bound_condition_3 : fibonacci_growth_condition := by
  intro h M _ _ _ O K₀ D hq hD z hz
  obtain ⟨Ξ, h_loc_23822, hb⟩ := h M O hq K₀ z hz
  exact (O.valuation_le_one_iff _).1
    (hb False D fun g hg => ⟨(O.valuation_le_one_iff _).2 (hD g (h_loc_23822 g hg)), False.elim⟩).1

end w_arith.Deduction_1.RationalValues_1
