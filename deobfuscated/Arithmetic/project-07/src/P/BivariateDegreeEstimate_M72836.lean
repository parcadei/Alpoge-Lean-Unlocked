module
public import P.WeightedLinearOperator_M29572

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial

namespace bivariate_total_degree_bound

lemma bivariate_eq_sum_monomials (G : ℚ[X][X]) : weighted_linear_operator G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i := by
  unfold weighted_linear_operator
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]

lemma total_degree_binary_monomial_le (c : ℚ) (i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ j * MvPolynomial.X (1 : Fin 2) ^ i).totalDegree ≤ i + j := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  omega

end bivariate_total_degree_bound

open bivariate_total_degree_bound in
theorem bivariate_degree_estimate : bivariate_total_degree_bound := by
  intro G r hG
  rw [bivariate_eq_sum_monomials]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (total_degree_binary_monomial_le _ i j).trans ?_
  by_contra h
  exact (mem_support_iff.mp hj) (hG i j (not_le.mp h))

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
