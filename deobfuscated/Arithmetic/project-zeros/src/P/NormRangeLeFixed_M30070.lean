import Mathlib
import P.IntegralDifferentialTensorLattice_M98769

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

variable {A : Type*} [AddCommGroup A]

theorem endomorphism_power_commute (σ : AddMonoid.End A) (n : ℕ) : endomorphism_power σ n * σ = σ * endomorphism_power σ n := by
  unfold endomorphism_power
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)

theorem one_sub_mul_geometric_sum (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * endomorphism_power σ n = 1 - σ ^ n := by
  unfold endomorphism_power
  exact mul_neg_geom_sum σ n

theorem norm_range_le_fixed (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (endomorphism_power σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * endomorphism_power σ n) a = 0
  rw [one_sub_mul_geometric_sum, hσ, sub_self]
  rfl

theorem difference_range_le_norm_ker (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (endomorphism_power σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (endomorphism_power σ n * (1 - σ)) a = 0
  have h : endomorphism_power σ n * (1 - σ) = (1 - σ) * endomorphism_power σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, endomorphism_power_commute]
  rw [h, one_sub_mul_geometric_sum, hσ, sub_self]
  rfl

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1
