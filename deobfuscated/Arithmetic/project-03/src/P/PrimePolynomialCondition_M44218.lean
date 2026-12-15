module
public import P.DyadicScaleBounds_M53251

@[expose] public section

namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

theorem prime_polynomial_condition_18 : multivariate_polynomial_estimate_9 := by
  intro p _ a b r k h g om Q hQ
  obtain ⟨s, w, n, c, hs, hrel, hdvd, heq⟩ := hQ
  refine ⟨s, w, n, fun j => h ^ k * g * c j, hs, hrel, fun j => ?_, ?_⟩
  · have hle : r + k - p * j ≤ k + (r - p * j) := by omega
    calc h ^ (r + k - p * j) ∣ h ^ (k + (r - p * j)) := pow_dvd_pow h hle
      _ = h ^ k * h ^ (r - p * j) := pow_add h k _
      _ ∣ h ^ k * g * c j := by
        rw [mul_assoc]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (hdvd j) g)
  · calc Polynomial.C s * (Polynomial.C (h ^ k * g) * Q) = Polynomial.C (h ^ k * g) * (Polynomial.C s * Q) := by ring
      _ = _ := by
        rw [heq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul]
        ring

end w_arith.Roth_1.NaturalScalarFamilyCondition
