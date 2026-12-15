import P.CoefficientHeightMonomialLe_M03596
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds_1.MultivariateArithmetic.IntegralPolynomialCalculus
open MvPolynomial

namespace IntegralPolynomialIdentities

variable {σ : Type}

theorem coefficient_height_eq_sum_of_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    ExplicitBounds_1.coefficient_height P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold ExplicitBounds_1.coefficient_height
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem coefficient_height_zero : ExplicitBounds_1.coefficient_height (0 : MvPolynomial σ ℤ) = 0 := by
  simp [ExplicitBounds_1.coefficient_height]

theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : ExplicitBounds_1.coefficient_height (P + Q) ≤ ExplicitBounds_1.coefficient_height P + ExplicitBounds_1.coefficient_height Q :=
    by
  classical
  rw [coefficient_height_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    coefficient_height_eq_sum_of_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    coefficient_height_eq_sum_of_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coefficient_height_sum_le_2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds_1.coefficient_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ExplicitBounds_1.coefficient_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficient_height_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coefficient_height_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_height_monomial_le (m : σ →₀ ℕ) (c : ℤ) : ExplicitBounds_1.coefficient_height (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coefficient_height_zero]
  · simp [ExplicitBounds_1.coefficient_height, support_monomial, hc]

theorem coefficient_height_mul_le (P Q : MvPolynomial σ ℤ) : ExplicitBounds_1.coefficient_height (P * Q) ≤ ExplicitBounds_1.coefficient_height P * ExplicitBounds_1.coefficient_height Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coefficient_height_sum_le_2 _ _).trans ?_
  unfold ExplicitBounds_1.coefficient_height
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, coefficient_height_monomial_le, Int.natAbs_mul]

theorem coefficient_height_one : ExplicitBounds_1.coefficient_height (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', coefficient_height_monomial_le]
  rfl

theorem coefficient_height_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds_1.coefficient_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ExplicitBounds_1.coefficient_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficient_height_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coefficient_height_pow_le (P : MvPolynomial σ ℤ) (n : ℕ) : ExplicitBounds_1.coefficient_height (P ^ n) ≤ ExplicitBounds_1.coefficient_height P ^ n := by
  simpa using coefficient_height_prod_le (Finset.range n) fun _ => P

theorem support_coord_le_total_degree (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem total_degree_pderiv_le_of_le_succ (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem coefficient_height_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) :
    ExplicitBounds_1.coefficient_height (pderiv i P) ≤ P.totalDegree * ExplicitBounds_1.coefficient_height P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, coefficient_height_monomial_le, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (support_coord_le_total_degree P ha i)

variable {τ : Type}

end IntegralPolynomialIdentities

end ExplicitBounds_1.MultivariateArithmetic.IntegralPolynomialCalculus
