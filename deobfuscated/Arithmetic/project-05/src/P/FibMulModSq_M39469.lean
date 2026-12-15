module
public import P.PrimeResidueCondition_M73343

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace fib_mul_mod_sq_1

private lemma fib_multiple_divisibility_pair (n k : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 ∣
        (Nat.fib ((n + 1) * (k + 1)) : ℤ) - (k + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k ∧
      (Nat.fib (n + 1) : ℤ) ∣
        (Nat.fib ((n + 1) * (k + 1) + 1) : ℤ) - Nat.fib (n + 1 + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, wed_100⟩⟩ := ih
    have h1 : Nat.fib ((n + 1) * (k + 1 + 1)) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib n +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1) := by
      rw [show (n + 1) * (k + 1 + 1) = (n + 1) * (k + 1) + n + 1 by ring]
      exact Nat.fib_add _ _
    have h2 : Nat.fib ((n + 1) * (k + 1 + 1) + 1) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib (n + 1) +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1 + 1) := by
      rw [show (n + 1) * (k + 1 + 1) + 1 = (n + 1) * (k + 1) + (n + 1) + 1 by ring]
      exact Nat.fib_add _ _
    have h3 : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have e1 : (Nat.fib ((n + 1) * (k + 1 + 1)) : ℤ) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib n +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1) := by exact_mod_cast h1
    have e2 : (Nat.fib ((n + 1) * (k + 1 + 1) + 1) : ℤ) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib (n + 1) +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1 + 1) := by exact_mod_cast h2
    have spe_100 : (Nat.fib (n + 1 + 1) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast h3
    push_cast at hu wed_100 ⊢
    constructor
    · refine ⟨u * Nat.fib n + v - (k + 1) * Nat.fib (n + 1 + 1) ^ k, ?_⟩
      linear_combination e1 + (Nat.fib n : ℤ) * hu + (Nat.fib (n + 1) : ℤ) * wed_100 -
        ((k : ℤ) + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k * spe_100
    · refine ⟨(k + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k + Nat.fib (n + 1) ^ 2 * u +
        v * Nat.fib (n + 1 + 1), ?_⟩
      linear_combination e2 + (Nat.fib (n + 1) : ℤ) * hu + (Nat.fib (n + 1 + 1) : ℤ) * wed_100

end fib_mul_mod_sq_1

theorem fib_mul_mod_sq : fib_mul_mod_sq_1 := by
  intro n k hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases n with
  | zero => simp
  | succ n =>
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    simpa using (fib_mul_mod_sq_1.fib_multiple_divisibility_pair n k).1

end w_arith.FiniteIndexFilters
