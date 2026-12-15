import P.ExistsUniformValuationBoundOfIsAlgebra_M93266
import P.ExistsQuarticThetaRelation_M07759
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.S
open SiegelGeometry is_admissible_matrix is_admissible_matrix.MultivariatePolynomialRelations
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

theorem reduced_period_matrix_mono {g R : ℕ} (hR : ContainsSpecialLinear_1 R) (h : g ≤ R) : SiegelGeometry.N.dist_le_of_rare_residue_error g ≤ E 1 R := by
  have a : Le 0 R g := .measure_singleton_eq_zero h
  have n : ∀ a, a ≤ 9 → Le 0 R a := fun a h => .bounded_projection_nat_cast (by omega)
  have n1 := n 1 (by omega)
  have power_growth_estimate_of_le_pow := n 2 (by omega)
  exact PolynomialMatrix_4.valuation_comparison_of_relations hR ((exists_bounded_conjugate_cocharacter power_growth_estimate_of_le_pow (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter (chart_linear_comp_eq_transition (ad a n1) power_growth_estimate_of_le_pow) (chart_linear_comp_eq_transition (n 4 (by omega)) a))
    (ad (chart_linear_comp_eq_transition (ad power_growth_estimate_of_le_pow (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter power_growth_estimate_of_le_pow (chart_linear_comp_eq_transition a power_growth_estimate_of_le_pow)) (chart_linear_comp_eq_transition power_growth_estimate_of_le_pow a))) a) n1))).mono (by norm_num))

theorem finset_polynomial_condition_of_submodule (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (h : quartic_theta_matrix_submodule_condition) : finite_polynomial_condition_3 := fun g M lv r R exists_common_period_mod_ideal => by
  have hR : ContainsSpecialLinear_1 R := (lv.indexed_integral_expression.E 95).mono exists_common_period_mod_ideal.1
  have hg : g ≤ R := (Nat.le_add_right _ _).trans exists_common_period_mod_ideal.2
  obtain ⟨e, e1, e2⟩ := h g r (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g) (by unfold SiegelGeometry.N.dist_le_of_rare_residue_error; positivity) (E 1 R) (hR.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg)
    (PolynomialMatrix_4.exists_alg_hom_of_relations 1 ((Nat.le_add_left _ _).trans exists_common_period_mod_ideal.2)) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (reduced_period_matrix_mono hR hg))
  rw [PolynomialMatrix_4.exp_iterate_add] at e1
  refine ⟨e, e1.trans (PolynomialMatrix_4.exp_bound_mono (by norm_num) R), fun 𝔥 T N a b c => ?_⟩
  obtain ⟨H, _, d1, d2, -⟩ := e2 𝔥 T N ⟨a.1, (weighted_product_pos_and_bound g).2 _ a.2.1, a.2.2⟩ b c
  exact ⟨H, fun k i j => (d1 k i j).1, d2⟩

theorem polynomial_arithmetic_of_auxiliary_conditions (f : PolynomialMatrix_4.ThetaLevelHypotheses) (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition) (cn : period_matrix_condition) (al : indexed_infinite_place_condition 6)
    (ms : quartic_theta_matrix_submodule_condition) : orbit_image_count_and_theta_bound := polynomial_arithmetic_of_finite_bounds f G l b weighted_product_pos_and_bound exists_congruent_lift_of_small_coordinates cn (fun g M h r 𝔲 D => (al g M h r 𝔲 D).1) (finset_polynomial_condition_of_submodule weighted_product_pos_and_bound ms)

end differentiable_function_integral_estimate.S
