module
public import P.ModularTorsionCoordinate_M25666
public import P.EvalTranslate_M33446
public import P.LeSupRootsPow_M71568
public import P.WeightedPolynomialValuationBound_M58173
public import P.ValuationRootLeOfCoeffBounds_M55611

@[expose] public section

namespace Corollaries_1

open scoped NNReal

theorem polynomial_valuation_principle_1 : polynomial_valuation_principle := by
  intro K _ v μ₀ e x₀ x Q y he hQ hx hint exists_weighted_homogeneous_monic_relation hy
  set r : ℝ≥0 := ⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k) with h_arg_1849
  have hr1 : r ≤ 1 := sup_roots_le_one e _ fun k =>
    (v.map_sub (x k) (x₀ k)).trans (max_le (hx k).2 (hx k).1)
  have ht : ∀ k, v ((x - x₀) k) ≤ r ^ e k := fun k =>
    show v (x k - x₀ k) ≤ r ^ e k from le_sup_roots_pow e he (fun j => v (x j - x₀ j)) k
  have projection_intertwines_matrix : (Q.map (MvPolynomial.eval x)).Monic := hQ.map _
  have h_le_2070 : (Q.map (MvPolynomial.eval x)).natDegree = Q.natDegree := hQ.natDegree_map _
  refine valuation_root_le_of_coeff_bounds_1 v _ (r ^ μ₀) y projection_intertwines_matrix (fun i hi => ?_) hy
  rw [Polynomial.coeff_map, h_le_2070, ← pow_mul]
  have h_loc_20222 := eval_translate x₀ (x - x₀) (Q.coeff i)
  rw [sub_add_cancel] at h_loc_20222
  rw [← h_loc_20222]
  refine weighted_polynomial_valuation_bound v e _ r (x - x₀) _ hr1 ht (hint i) ?_
  intro m hm
  rw [mul_comm]
  exact exists_weighted_homogeneous_monic_relation i m hm

end Corollaries_1
