import P.MappedPolynomialMemWittRelationSpan_M98386

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open MvPolynomial

namespace univariate_reduction_condition

theorem prod_erase_pow_eq_prod_pow_sum {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i =
      ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end univariate_reduction_condition

theorem univariate_reduction : univariate_reduction_condition := by
  intro K _ d r mem_of_pow_mem_2 E h δ
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  unfold auxiliary_coefficient_polynomial_1
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold distinguished_coordinate_monomial coordinate_degree_bound
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [univariate_reduction_condition.prod_erase_pow_eq_prod_pow_sum
    (fun i => (X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) : MvPolynomial (SevenIndexConstraint r × Fin d) K)) (fun i : Fin d => E ((i : ℕ) + 1))]

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
