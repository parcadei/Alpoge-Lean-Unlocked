module
public import P.PrimeCutoff_M60889

@[expose] public section

namespace w_arith.FiniteIndexFilters

theorem finite_prime_count_estimate : prime_count_condition_3 := by
  intro m t hm h_loc_22908
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  by_contra hle
  have hsq := h_loc_22908 (p - m) (by omega) (by omega)
  rw [show m + (p - m) = p by omega] at hsq
  exact hsq hp.squarefree

end w_arith.FiniteIndexFilters
