module
public import P.EffectivePrimeSquareSelection_M32268
public import P.NcardLeOfCountBound_M91978

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open w_arith.FiniteIndexFilters.prime_count_of_prime_set_bound in
theorem finite_prime_family_estimate : finite_prime_configuration := by
  intro c hT k hk N t ht
  have exists_spanning_coordinates : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ (prime_index_bound k : ℝ) / (t : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) exists_spanning_coordinates.le
  have hstart : 1 ≤ prime_family_step c k := by simp [prime_family_step]
  have key := ncard_le_of_count_bound
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    ((prime_index_bound k : ℝ) / (t : ℝ) ^ k) hB (prime_family_step c k) hstart (fun x hx => by
      calc _ ≤ (prime_index_bound k : ℝ) * x / (t : ℝ) ^ k := hT k hk x t hx ht
        _ = (prime_index_bound k : ℝ) / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * ((prime_index_bound k : ℝ) / (t : ℝ) ^ k) * N := key
    _ = 2 * (prime_index_bound k : ℝ) * N / (t : ℝ) ^ k := by ring

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
