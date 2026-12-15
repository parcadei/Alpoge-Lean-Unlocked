import P.ArithmeticCompatibility_M13139
import P.ModularCoordinateMem_M73197

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Module Matrix Metric Filter Topology MvPolynomial
open SiegelGeometry (HomogeneousEliminationData DifferentiablePointGerm complex_family_growth WittCoordinateLift)
open is_admissible_matrix (bounded_doubled_coordinates)
open is_admissible_matrix.N (analytic_at_cone_coordinates analytic_on_nhd_unit_eval mem_unit_ball_iff exi_100 differentiable_point_germ_restrict eventually_ne_of_injective_fderiv differentiable_germ_monomial_map closed_subset)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}
set_option maxHeartbeats 800000 in
theorem _root_.AlgebraicPolynomials.polynomial_estimate_of_arithmetic_compatibility {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (exi_119 : relation_witness_polynomial_condition) (local_congruence_of_intertwining : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1) (as : AlgebraicPolynomials.indexed_infinite_place_condition_1 infinite_place_bounds_1) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1) : AlgebraicPolynomials.arithmetic_degree_bound_at_level infinite_place_bounds_1 := fun g =>
    differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (al g)) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (as g) (local_congruence_of_intertwining g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, local_congruence_of_intertwining⟩ r 𝔲 D h3 B κ _ θ h_arg_14064 hb V Z x₁ hV hx hO int_109 hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.adm_100 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.eval_ne_zero_iff_eventually hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := local_congruence_of_intertwining r 𝔲 D h3 B κ θ h_arg_14064 hb
  replace al := al r 𝔲 D h3 B κ θ h_arg_14064 hb
  have c1 := is_admissible_matrix.N.differentiable_coordinate_germ a.b hx.1 M
  obtain ⟨x, hT, e0, h1, h_loc_24669, h4⟩ := exists_local_witt_lift x₀ exi_119 hx (P := fun p => ((is_admissible_matrix.co M p.1 (none, c₀) ≠ 0 ∧ is_admissible_matrix.compare_compatible_matrix_images D.α (is_admissible_matrix.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, is_admissible_matrix.compare_compatible_matrix_images Z.β (is_admissible_matrix.co M p.1) i ≠ 0 ∧ is_admissible_matrix.compare_compatible_matrix_images Z.β' (is_admissible_matrix.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((eventually_ne_of_injective_fderiv c1 hc).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 D.α) hi)).and (eventually_ne_of_injective_fderiv (differentiable_theta_germ hx hb) hj)).and
      ((eventually_all.2 fun i => (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β) (hO.2 i).1).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) int_109)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ exists_generators_with_coordinate_ratios D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ h_arg_14064 hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := is_admissible_matrix.N.differentiable_coordinate_germ a.b hT.1 M
  have curve_point_vanishing_of_fiber_hypotheses : DifferentiablePointGerm fun t => exists_generators_with_coordinate_ratios D.θ θ (x t) := fun i => (differentiable_germ_monomial_map c2 D.α i.1).fun_mul (differentiable_theta_germ hT hb i.2)
  replace c2 : DifferentiablePointGerm fun t => exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t) := fun i => (c2 i.1).fun_mul (differentiable_theta_germ hT hb i.2)
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := is_admissible_matrix.N.analytic_coordinate_germ_bound a.G m curve_point_vanishing_of_fiber_hypotheses fun t h => ⟨modular_coordinate_mem hT t h, (n0 t h).2⟩
  have integer_ring_criterion_of_saturation : DifferentiablePointGerm fun t => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) (i₀, j₀) (x t) := fun i => (curve_point_vanishing_of_fiber_hypotheses i).fun_div (curve_point_vanishing_of_fiber_hypotheses _) fun t h => (n0 t h).2
  have curve_point_bound_of_auxiliary_bounds : DifferentiablePointGerm fun t => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have h_le_6298 := (a.G.f.siegel_polynomial_condition_4 _ _ _ _ _ integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds invariant_period_coefficient).2 fun j => is_admissible_matrix.N.exists_polynomial_of_pointwise_algebraicity a.k integer_ring_criterion_of_saturation (f := fun t => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => curve_point_bound_of_auxiliary_bounds j) fun t ht => is_admissible_matrix.N.algebraic_over_coordinate_ratios (x := exists_generators_with_coordinate_ratios D.θ θ (x t)) (n0 t ht).2 (relation_preserved_by_tensor_right (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.matrix_admissibility g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have iterate_two_pow_le_ack := a3 _ _ (growth_of_smooth_composition a exists_square_decomposition_of_quartic hT a1 a2) h_le_6298
  have le_one_sub_inv_mul := a3 _ _ (h_loc_24669 _ (hr l a1 (h4 _ _ a1 a2))) h_le_6298
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have derivative_transformed_section := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := closed_subset tez_100.1 twm_100
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := intersection_dimension_formula a D.symm a1
  obtain ⟨polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := intersection_dimension_formula a D.symm (analytic_set_eq_inter a a1 (nm _ m0)).1
  have mixed_sum_le_cube := valuation_bound_antitone l1 polynomial_bound_by_sixth_power (analytic_set_eq_inter a n1 (nm _ m0)).1 (auxiliary_sets_monotone ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have triple_mul_le_cube := is_admissible_matrix.dyadic_bound_mono (inf_le_inf_left (bounded_doubled_coordinates g 𝔲) (inf_le_left (a := l) (b := witt_lie_lift 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, tez_100, twm_100, analytic_tensor_entry V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := analytic_tensor_entry _ (al _ _ n1 le_sup_left).1.1 (fun t h => mem_orbit_closure_of_mem (auxiliary_sets_monotone (l := l) (k := (bounded_doubled_coordinates g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have continuity_condition_9 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have h_ne_zero_678 := (congruence_preserves_membership height_bound_of_valuation_bounds l1 D.symm (is_admissible_matrix.germ_computable_of_mem a.l u) (generated_le_of_subset x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have h_le_1824 := derivative_transformed_section τ (closed_subset tez_100.1 hτ)
  have h_le_14 := derivative_transformed_section _ m0
  rw [← show τ = aeval_preserves_congruence γ δ z from e] at h_ne_zero_678
  simp only [map_aeval_eq_zero_of_ker_le]
  omega
end ArithmeticMatrix.J
end
