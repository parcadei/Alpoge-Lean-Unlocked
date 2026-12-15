module
public import P.PrimeIdealBound_M36452

@[expose] public section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1

open MvPolynomial

private lemma polynomial_size_eq_sum_of_support_subset_2 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    iterated_polynomial_size P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold iterated_polynomial_size
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem dedekind_number_field_condition_holds_2 : polynomial_size_triangle_inequality := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [polynomial_size_eq_sum_of_support_subset_2 (P + Q) (MvPolynomial.support_add),
    polynomial_size_eq_sum_of_support_subset_2 P hP, polynomial_size_eq_sum_of_support_subset_2 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1
