module

public import P.PrimeTsumEqLseries_M42143

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

theorem has_deriv_at_prime_series {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖a n‖ ≤ C) {w : ℂ}
    (hw : 1 < w.re) :
    HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z))
      (-∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w)) w := by
  have hf : (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z)) = LSeries (lseries_deriv_coeff a) := by
    funext z
    exact prime_tsum_eq_lseries a z
  have hg : ∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) =
      LSeries (lseries_deriv_coeff fun n => a n * (Real.log n : ℂ)) w :=
    prime_tsum_eq_lseries (fun n => a n * (Real.log n : ℂ)) w
  have hl : LSeries.logMul (lseries_deriv_coeff a) = lseries_deriv_coeff fun n => a n * (Real.log n : ℂ) := by
    funext n
    simp only [LSeries.logMul, lseries_deriv_coeff]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hab : LSeries.abscissaOfAbsConv (lseries_deriv_coeff a) < w.re :=
    (abscissa_deriv_coeff_le_one hC).trans_lt (by exact_mod_cast hw)
  rw [hf, hg, ← hl]
  exact LSeries_hasDerivAt hab

end com_125.InvariantPolynomialCorrespondence
