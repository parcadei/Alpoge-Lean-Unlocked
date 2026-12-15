import P.ArithmeticCompatibility_M13139
import P.PolynomialBoundOfEmbeddingWeights_M43181

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace is_admissible_matrix.PolynomialSpecialization_18
open SiegelGeometry is_admissible_matrix.C Filter Topology MvPolynomial Matrix
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (f : ComplexMatrixHypotheses) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (b : ThetaMonodromyCriterion g r M 𝒯) {𝔩 : Lie (g + r)} {T : WittCoordinateLift (g + r)}
include l f in
theorem _root_.AlgebraicPolynomials.local_orbit_comparison {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (g : ℕ) : differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r (𝔩 : Lie (g + r)) T, lie_subspace_compatible 𝔩 T → ∃ s, ∀ z ∈ theta_coordinate_value_pow_four_transform g r,
    (∀ f ∈ exists_valuation_comparison_family (co M), (∀ y ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T, f y = 0) → f z = 0) → ∃ δ : GermExpressionBound (g + r), (lie_subspace_compatible 𝔩 (arithmeticAction_1 δ.1 s) ∧ dyadic_quadratic_valuation_bound 𝔩 (arithmeticAction_1 δ.1 s) = dyadic_quadratic_valuation_bound 𝔩 T) ∧
      ∃ γ ∈ iterated_ratio_analytic_criterion g r M, arithmeticAction_1 γ.1 z ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (arithmeticAction_1 δ.1 s) := differentiable_function_integral_estimate.arithmetic_index_condition.mono (lb.pair g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.module_condition_1 g r).2.1
  have m := (q T n.1).1.small_range_inf_normalizer l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : bounded_doubled_coordinates g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.special_linear g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (definable_formula_exists_arrays z hz s s2.1).1 fun P hP => (bracket_quadratic_form_le P hP).2.elim fun k hk =>
    h _ (exi_113 (co M) (co M s) hk) fun y hy => (definable_formula_exists_arrays y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [one_matrix_action, one_matrix_action]
      exact ⟨m.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le T hy), s2, ((l.analytic_continuity_2 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.analytic_continuity_2 g r 𝔩 _ ((((l.module_condition_1 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.transform_subobject_le_lie l).trans inf_le_right))).2.1 _ curve_point_vanishing_of_fiber_hypotheses
  have e := (l.modular_compatibility_1 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 curve_point_vanishing_of_fiber_hypotheses c2).2.1
  rw [s2.twice_valuation_bound_eq_lift_add_finrank l c2, m.twice_valuation_bound_eq_lift_add_finrank l c1, ← (l.modular_compatibility_1 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (mem_analytic_sequence_of_transform 𝔩 c1.1)⟩
end is_admissible_matrix.PolynomialSpecialization_18
end
noncomputable section
namespace is_admissible_matrix.PolynomialSpecialization_18
open SiegelGeometry is_admissible_matrix.C Filter Topology MvPolynomial Matrix
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ArithmeticMatrix.observable_filtration_of_binary_height_bound (algebraic_of_affine_coordinates filtration_polynomial_data exists_multiple_of_eigenvalue_mem local_parameter local_parameter_mem_of_elimination)
theorem _root_.AlgebraicPolynomials.polynomial_bound_of_embedding_weights {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : ArithmeticMatrix.EmbeddingWeightHypotheses) : AlgebraicPolynomials.infinite_place_polynomial_bound_1 infinite_place_bounds_1 := fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (AlgebraicPolynomials.local_orbit_comparison a.l a.b lb g)) fun M _ ⟨⟨c, 𝒯, hg⟩, commuting_span_involution_bound⟩ r 𝔩 T n => by
  have b := a.b.adm_100 g r M c 𝒯 hg
  obtain ⟨⟨h_arg_14064, local_congruence_of_intertwining⟩, -⟩ := a.b.finite_index_condition_24 g r M c 𝒯 hg
  obtain ⟨s, commuting_span_involution_bound⟩ := commuting_span_involution_bound r 𝔩 T n
  have hW : analytic_sequence_of_auxiliary_hypotheses 𝔩 T ⊆ theta_coordinate_value_pow_four_transform g r := fun _ h => h.1
  have : Countable (GermExpressionBound (g + r)) := have : Countable (upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, submodule_size_bound, r1⟩ := algebraic_of_affine_coordinates a.G a.k local_congruence_of_intertwining hW (m := dyadic_quadratic_valuation_bound 𝔩 T) (fun δ : {δ : GermExpressionBound (g + r) // lie_subspace_compatible 𝔩 (arithmeticAction_1 δ.1 s) ∧ dyadic_quadratic_valuation_bound 𝔩 (arithmeticAction_1 δ.1 s) = dyadic_quadratic_valuation_bound 𝔩 T} =>
    analytic_sequence_of_auxiliary_hypotheses 𝔩 (arithmeticAction_1 δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.admissible_continuity g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, analytic_comp_along_curve a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := commuting_span_involution_bound z h.1 h.2; ⟨⟨δ, d⟩, _, e, polarization_symm (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.admissible_continuity g r 𝔩 T n
  obtain ⟨v, f, -⟩ := filtration_polynomial_data a.G a.k local_congruence_of_intertwining hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (analytic_comp_along_curve a.b h) (scalar_eq_zero_of_tangent_relation a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := exists_finite_valuation_cover_2 a.G a.l b n (fun s k => ArithmeticMatrix.exponential_coordinate_list.finite_translates_meeting_compact a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := exists_multiple_of_eigenvalue_mem K2 (fun x u => coeff_ne_zero_of_det_transform b (K1 u).1) (fun c => (continuous_on_coordinate_map a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, ArithmeticMatrix.observable_filtration_of_binary_height_bound.projective_ratio_map (ArithmeticMatrix.observable_filtration_of_binary_height_bound.right_coordinate_ne_zero p q0) h0 ((funext fun i => (C.homogeneous_coordinate_ratios p c i).symm).trans e)⟩) K submodule_size_bound r1
  refine (congrArg (F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (exists_valuation_comparison_family (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact local_parameter_mem_of_elimination ⟨hy.1, fun _ _ e => e y hy⟩ (matrix_action_mem_of_maps_le a.G a.l (germ_computable_of_mem a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end is_admissible_matrix.PolynomialSpecialization_18
end
