module

public import P.CyclotomicGaloisCharacter_M40157
public import P.ExistsDifferentiablePrimeCorrection_M64602
public import P.TendstoConstDivLogNhdsGtZero_M18924
public import P.GaloisPrimeWeightCondition_M48539
public import P.IsOpenRightHalfPlane_M66954

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

open NumberField

theorem exists_differentiable_galois_extension (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shift_density_condition (galois_prime_weight L) (exceptional_primes L) δ)
    (c : L ≃ₐ[ℚ] L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (galois_prime_weight L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  refine exists_half_plane_extension fun δ hδ prime_measure_eq_3 => ?_
  exact exists_differentiable_prime_correction (galois_prime_weight_condition L) (exceptional_primes_condition L) hδ prime_measure_eq_3.le
    (h δ hδ prime_measure_eq_3) c

end com_125.InvariantPolynomialCorrespondence
