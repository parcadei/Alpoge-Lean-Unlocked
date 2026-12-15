module

public import P.GaloisPrimeWeight_M29208
public import P.AssociatedIdealPrime_M35620
public import P.TwoLeAbsNormMaximalIdeal_M91662
public import P.SummablePrimeIdealNormNegRpow_M15751

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology NumberField


theorem dedekind_zeta_eq_exp_prime_sum (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (prime_field_degree K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_local_factor K P.1 w,
    differentiable_on_prime_ideal_series K, fun w hw ↦ ?_⟩
  rw [← exp_prime_log_sum_eq_zeta K hw, ← dedekind_prime_sum_expansion K hw,
    ← (dedekind_prime_ideal_series K hw).tsum_add (summable_prime_ideal_series K (by linarith))]
  congr 1
  refine tsum_congr fun P ↦ ?_
  simp only [ideal_local_factor, prime_ideal_factor]
  ring

end com_125
