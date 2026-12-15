import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace ExplicitBounds_1
open MvPolynomial

variable {σ : Type}

def coefficient_height (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem total_degree_monomial_le (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem coefficient_height_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coefficient_height P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  rw [coefficient_height_eq_sum_of_support_subset support_add, coefficient_height_eq_sum_of_support_subset Finset.subset_union_left,
    coefficient_height_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem coefficient_height_neg (P : MvPolynomial σ ℤ) : coefficient_height (-P) = coefficient_height P := by
  simp [coefficient_height]

theorem coefficient_height_monomial_le (m : σ →₀ ℕ) (c : ℤ) : coefficient_height (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [coefficient_height]
  · simp [coefficient_height, support_monomial, hc]

theorem coefficient_height_zero : coefficient_height (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coefficient_height]

theorem coefficient_height_one : coefficient_height (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coefficient_height_monomial_le, Int.natAbs_one]

theorem coefficient_height_sum_le_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_height (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coefficient_height (f j) :=
  Finset.le_sum_of_subadditive coefficient_height coefficient_height_zero.le coefficient_height_add_le s f

theorem coefficient_height_mul_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P * Q) ≤ coefficient_height P * coefficient_height Q := by
  calc coefficient_height (P * Q)
      = coefficient_height (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (coefficient_height_sum_le_2 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (coefficient_height_sum_le_2 _ _).trans_eq <| by simp_rw [coefficient_height_monomial_le]
    _ = coefficient_height P * coefficient_height Q := by
        simp_rw [coefficient_height, Finset.sum_mul_sum, Int.natAbs_mul]

theorem coefficient_height_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : coefficient_height (P ^ k) ≤ coefficient_height P ^ k := by
  induction k with
  | zero => simp [coefficient_height_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coefficient_height_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_height (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coefficient_height (f j) :=
  Finset.le_prod_of_submultiplicative coefficient_height coefficient_height_one.le coefficient_height_mul_le s f

theorem nat_le_pow_of_two_le {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem coefficient_height_nat_cast (c : ℤ) : coefficient_height (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, coefficient_height_monomial_le]

theorem coefficient_height_X (i : σ) : coefficient_height (X i : MvPolynomial σ ℤ) = 1 :=
  coefficient_height_monomial_le _ 1

end ExplicitBounds_1
