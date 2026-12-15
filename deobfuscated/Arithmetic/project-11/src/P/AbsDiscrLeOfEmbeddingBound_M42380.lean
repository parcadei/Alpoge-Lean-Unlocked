import P.PrimeStabilizerCondition_M41859

section

noncomputable section
open NumberField Module

namespace ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.has_adic_valuation
open CountingFields_1

theorem abs_discr_le_of_embedding_bound_1 (dvd : discriminant_dvd_rank_power) (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ≤ m ^ (finrank ℚ K ^ 2 + 1) := by
  have hd : (discr K).natAbs ∣ m ^ finrank ℚ K ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (dvd K m hm h)
    simpa [Int.natAbs_pow] using this
  calc (discr K).natAbs ≤ m ^ finrank ℚ K ^ 2 := Nat.le_of_dvd (pow_pos hm _) hd
    _ ≤ m ^ (finrank ℚ K ^ 2 + 1) := Nat.pow_le_pow_right hm (Nat.le_succ _)

end ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.has_adic_valuation
