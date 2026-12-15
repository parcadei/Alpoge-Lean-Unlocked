module
public import P.PrimeFamilyStep_M66058

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

def periodic_count_error : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) → ∀ N : ℕ,
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) - ({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q * N| ≤
      2 * q

def real_estimate_condition_2 : Prop :=
  ∀ z g m : ℕ, prime_selection_condition_1 z g (m + z.factorial ^ 2) ↔ prime_selection_condition_1 z g m

def real_estimate_condition : Prop :=
  ∀ z g N : ℕ, 1 ≤ z → 1 ≤ g →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ) -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ prime_selection_condition_1 z g m}.ncard : ℝ)| ≤
      ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def real_bound : Prop := finite_prime_set_condition_1 → shifted_large_prime_square_count_bound → real_estimate_condition

def real_estimate_condition_1 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ j N N' : ℕ, prime_index_bound_1 g j ≤ N → prime_index_bound_1 g j ≤ N' →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ) / N -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N' ∧ Squarefree m ∧ prime_cutoff_1 m = g}.ncard : ℝ) / N'| ≤
      1 / ((j : ℝ) + 1)

def squarefree_gap_frequency_cauchy : Prop :=
  periodic_count_error → real_estimate_condition_2 → real_estimate_condition → real_estimate_condition_1

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
