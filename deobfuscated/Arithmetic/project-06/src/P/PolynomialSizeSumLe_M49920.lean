module
public import P.PrimeIdealBound_M36452

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1

open MvPolynomial

namespace polynomial_size_submultiplicative

private lemma polynomial_size_eq_sum_of_support_subset_2 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    iterated_polynomial_size P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold iterated_polynomial_size
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma nested_polynomial_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [polynomial_size_eq_sum_of_support_subset_2 (P + Q) (MvPolynomial.support_add),
    polynomial_size_eq_sum_of_support_subset_2 P hP, polynomial_size_eq_sum_of_support_subset_2 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma polynomial_size_sum_le_1 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma polynomial_size_monomial_le_1 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    iterated_polynomial_size (monomial m c) ≤ c.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end polynomial_size_submultiplicative

open polynomial_size_submultiplicative in
theorem polynomial_size_mul_le_1 : polynomial_size_submultiplicative := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc iterated_polynomial_size (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, iterated_polynomial_size (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        polynomial_size_sum_le_1 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (polynomial_size_sum_le_1 _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact polynomial_size_monomial_le_1 _ _
    _ = iterated_polynomial_size P * iterated_polynomial_size Q := by
        rw [iterated_polynomial_size, iterated_polynomial_size, Finset.sum_mul_sum]

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1
