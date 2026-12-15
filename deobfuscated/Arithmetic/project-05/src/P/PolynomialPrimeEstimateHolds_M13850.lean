module
public import P.ConstantPowerFreeCount_M96904

@[expose] public section

namespace w_arith.FinitePolynomialEstimates

theorem polynomial_prime_estimate_holds : polynomial_prime_growth_condition := by
  intro n
  unfold prime_power_condition_2
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  have key : ∀ p : ℕ, ((p : ℤ) ^ 2 ∣ n ↔ p * p ∣ n.natAbs) := fun p => by
    rw [sq, ← Int.natCast_mul, Int.natCast_dvd]
  constructor
  · intro h
    refine ⟨?_, fun p hp hdvd => h p hp ((key p).1 hdvd)⟩
    rintro rfl
    exact h 2 Nat.prime_two (by simp)
  · rintro ⟨-, h⟩ p hp hdvd
    exact h p hp ((key p).2 hdvd)

end w_arith.FinitePolynomialEstimates
