module
public import P.WeierstrassCoordinateLaws_M81398

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {ι k : Type*} [Field k]

theorem linear_factor_product_monic (a : ι → k) (s : Finset ι) : (linear_factor_product a s).Monic :=
  monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2

theorem linear_factor_product_nat_degree (a : ι → k) (s : Finset ι) : (linear_factor_product a s).natDegree = 2 * s.card := by
  rw [linear_factor_product, natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2]
  simp [mul_comm]

private theorem nat_degree_hermite_term_le (a c d : ι → k) (s : Finset ι) {t : ι} (ht : t ∈ s) :
    ((C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree ≤
      2 * s.card - 1 := by
  have h1 : (C (c t) + C (d t) * (X - C (a t))).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree = 2 * (s.card - 1) := by
    rw [← Finset.card_erase_of_mem ht]
    exact linear_factor_product_nat_degree a (s.erase t)
  have h3 : 0 < s.card := Finset.card_pos.mpr ⟨t, ht⟩
  refine natDegree_mul_le.trans ?_
  omega

private theorem nat_degree_x_mul_linear_factor_product (a : ι → k) (s : Finset ι) :
    (X * linear_factor_product a s).natDegree = 2 * s.card + 1 := by
  rw [monic_X.natDegree_mul (linear_factor_product_monic a s), natDegree_X, linear_factor_product_nat_degree, add_comm]

private theorem degree_erased_product_lt (a c d : ι → k) (s : Finset ι) :
    (∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).degree <
      (X * linear_factor_product a s).degree := by
  refine degree_lt_degree ?_
  rw [nat_degree_x_mul_linear_factor_product]
  refine (natDegree_sum_le_of_forall_le _ _ fun t ht => nat_degree_hermite_term_le a c d s ht).trans_lt ?_
  omega

theorem auxiliary_polynomial_monic_4 (a c d : ι → k) (s : Finset ι) : (auxiliary_polynomial_of_finset a c d s).Monic :=
  (monic_X.mul (linear_factor_product_monic a s)).add_of_left (degree_erased_product_lt a c d s)

theorem nat_degree_auxiliary_polynomial_1 (a c d : ι → k) (s : Finset ι) :
    (auxiliary_polynomial_of_finset a c d s).natDegree = 2 * s.card + 1 := by
  rw [auxiliary_polynomial_of_finset, natDegree_add_eq_left_of_degree_lt (degree_erased_product_lt a c d s),
    nat_degree_x_mul_linear_factor_product]

theorem eval_hermite_eq_product_mul (a c d : ι → k) (s : Finset ι) {x : k} (hx : ∀ t ∈ s, x ≠ a t) :
    (auxiliary_polynomial_of_finset a c d s).eval x = (linear_factor_product a s).eval x * finite_rational_expression a c d s x := by
  have hD : ∀ t ∈ s,
      (linear_factor_product a s).eval x = (∏ u ∈ s.erase t, (x - a u) ^ 2) * (x - a t) ^ 2 := by
    intro t ht
    simp only [linear_factor_product, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_erase_mul _ _ ht]
  simp only [auxiliary_polynomial_of_finset, finite_rational_expression, eval_add, eval_mul, eval_X, eval_finsetSum, eval_prod, eval_pow,
    eval_sub, eval_C]
  rw [mul_add, mul_comm (eval x (linear_factor_product a s)) x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x - a t ≠ 0 := sub_ne_zero.mpr (hx t ht)
  rw [hD t ht]
  field_simp

end Corollaries_1.SubspaceDegree
