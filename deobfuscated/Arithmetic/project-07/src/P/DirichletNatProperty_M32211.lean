module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

theorem dirichlet_nat_property : binary_value_bound_condition := by
  intro h_arg_7052 h_arg_10370 f hf
  have hbdd : BddBelow (Set.range (val f)) := by
    refine ⟨0, ?_⟩
    rintro _ hr
    rw [hf] at hr
    obtain ⟨n, rfl⟩ := hr
    exact Nat.cast_nonneg n
  obtain ⟨n, hn⟩ := h_arg_10370 f (h_arg_7052 f hbdd)
  exact hn (hf ▸ ⟨n, rfl⟩)

end w_arith.Deduction_1.BinaryValues_1
