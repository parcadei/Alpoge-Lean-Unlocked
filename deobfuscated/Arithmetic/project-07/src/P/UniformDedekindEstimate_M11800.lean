module
public import P.ModelLiftingPrinciples_M44629
public import P.CoeffSumBinaryMonomials_M83540

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin.is_adapted_family
open Polynomial Corollaries_1.PolynomialAdjoin.dedekind_uniform_bound_2

theorem uniform_dedekind_estimate : dedekind_uniform_bound_2 := by
  intro k _ _ n P H _ hP h_mem_1963 hH h_le_6846 h_le_6175
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := apply_linear_form_to_coefficients φ H with h_loc_7129
  have hne_106 : G ≠ 0 := fun h => hφ (by rw [← coeff_coeff_linear_map, ← h_loc_7129, h]; simp)
  have h_le_8386 : G.natDegree ≤ H.natDegree := projected_degree_le φ H
  have hco_100 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (projected_coeff_degree_le φ H i).trans (h_le_6175 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hne_106
    omega
  have key := w_arith.PolynomialMeasure_10.FixedPairDecomposition.polynomial_matrix_condition_holds_1 (2 * n) P G hP hdvd (polynomial_bounds_of_coeff_degrees h_mem_1963.1 h_mem_1963.2)
    (polynomial_bounds_of_coeff_degrees (by have := h_mem_1963.1; omega) hco_100)
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro z ⟨coordinate_height_bound_one, hz2⟩
    refine ⟨coordinate_height_bound_one, ?_⟩
    simp only [h_loc_7129, eval_eval_commutes_linear_map φ H h_le_6175, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end Corollaries_1.PolynomialAdjoin.is_adapted_family
