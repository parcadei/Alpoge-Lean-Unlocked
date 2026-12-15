module
public import P.RadicalLeFourPowLargestPrimeFactor_M94392

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

theorem radical_le_four_pow_log : radical_le_four_pow_largest_prime_factor := by
  intro m
  have hsub : m.primeFactors ⊆ (Finset.range (log_parameter_integrality m + 1)).filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), Nat.prime_of_mem_primeFactors hp⟩
    exact Finset.le_sup (f := id) hp
  calc naturalRadical_1 m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ (Finset.range (log_parameter_integrality m + 1)).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.1 hp).2.one_le
    _ = primorial (log_parameter_integrality m) := rfl
    _ ≤ 4 ^ log_parameter_integrality m := primorial_le_four_pow _

end w_arith.FiniteIndexFilters
