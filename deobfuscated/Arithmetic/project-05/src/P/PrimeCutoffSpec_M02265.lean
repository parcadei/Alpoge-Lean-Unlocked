module
public import P.PrimeCutoff_M60889

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace finite_prime_set_condition_1

theorem exists_positive_squarefree_shift (m : ℕ) : {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}.Nonempty := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - m, by omega, ?_⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact hp.squarefree

theorem prime_cutoff_spec (m : ℕ) : 1 ≤ prime_cutoff_1 m ∧ Squarefree (m + prime_cutoff_1 m) :=
  Nat.sInf_mem (exists_positive_squarefree_shift m)

end finite_prime_set_condition_1

open finite_prime_set_condition_1 in
theorem finite_prime_condition_7 : finite_prime_set_condition_1 := by
  intro m g hg
  constructor
  · rintro rfl
    refine ⟨(prime_cutoff_spec m).2, fun i hi hig hsq => ?_⟩
    have hle : prime_cutoff_1 m ≤ i := Nat.sInf_le ⟨hi, hsq⟩
    omega
  · rintro ⟨hsq, hnot⟩
    apply le_antisymm
    · exact Nat.sInf_le (⟨hg, hsq⟩ : g ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)})
    · by_contra hlt
      rw [not_le] at hlt
      exact hnot _ (prime_cutoff_spec m).1 hlt (prime_cutoff_spec m).2

end w_arith.FiniteIndexFilters
