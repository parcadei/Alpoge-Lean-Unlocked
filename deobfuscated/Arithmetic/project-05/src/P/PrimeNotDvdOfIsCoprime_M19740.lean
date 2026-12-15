module
public import P.ConstantPowerFreeCount_M96904

@[expose] public section

namespace w_arith.FinitePolynomialEstimates
open Polynomial

private theorem prime_not_dvd_of_is_coprime {a : ℤ} {l : ℕ} (hl : l.Prime) (h : IsCoprime a l) : ¬ (l : ℤ) ∣ a := by
  intro hdvd
  have hu : IsUnit (l : ℤ) := h.isUnit_of_dvd' hdvd dvd_rfl
  exact hl.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))

theorem prime_polynomial_condition_holds_3 : polynomial_prime_size_condition := by
  intro f h l hl
  obtain ⟨a, hcop, hsq⟩ := h l hl
  exact ⟨a, prime_not_dvd_of_is_coprime hl hcop, hsq⟩

end w_arith.FinitePolynomialEstimates
