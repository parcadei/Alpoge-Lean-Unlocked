import P.ArithmeticCompatibility_M13139
import P.PolynomialExpressionBoundMapOfMonomial_M41213

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.M
open MvPolynomial finite_scale_index ArithmeticMatrix.T ArithmeticMatrix.L PeriodDomainRepresentation
open Finsupp (degree mapDomain)
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (Closed_1 complex_point_set exists_valuation_comparison_family)
open is_admissible_matrix (Over spec_stalk_over_iff variable_over_subfield constant_over_subfield eval_bind_2 exists_bounded_conjugate_fields co)
open is_admissible_matrix.C (over_rename_of_injective over_mono local_congruence_of_intertwining eval_monomial_eq_coeff_mul exists_bounded_degree_map coeff_ne_zero_of_det_transform)
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
theorem _root_.AlgebraicPolynomials.arithmetic_degree_of_hypotheses {infinite_place_bounds_1 : ℕ} (a : EmbeddingWeightHypotheses) : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1 := fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(exists_generators_with_coordinate_ratios _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := elimination_of_nonzero_pairing p (coordinate_product_ne_zero (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (exists_doubled_coordinate_lift a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    homogeneous_elimination_sum ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (arithmeticAction_1 δ) ((exists_doubled_coordinate_lift a D.symm u).1 t).2)⟩)⟩⟩
theorem _root_.AlgebraicPolynomials.arithmetic_height_condition_of_compatibility {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) : AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1 := fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (lb.good g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have combine_algebra_blocks := a.b.adm_100 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.finite_index_condition_24 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := is_admissible_matrix.C.exists_common_degree D
  have mm : ∀ {γ δ}, is_admissible_matrix.laurent_series_compatible γ → δ ∈ B.D.norm_kronecker_eq_mul 3 → ∀ p ∈ B.X r, aeval_preserves_congruence γ δ p ∈ B.X r := fun u v p h =>
    ⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l u h.1, RationalBoxApproximation.matrix_action_mem_of_maps_le x.lv v h.2⟩
  have fwd : ∀ {γ δ}, is_admissible_matrix.laurent_series_compatible γ → δ ∈ B.D.norm_kronecker_eq_mul 3 → ∀ f ∈ exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios D.θ θ), ∃ f' ∈ exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (aeval_preserves_congruence γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a combine_algebra_blocks D u
    obtain ⟨G, g1, g2⟩ := polynomial_expression_bound_map_of_monomials x b (RationalBoxApproximation.mem_unit_bound_of_transformation x.lv (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (elimination_on_chart_overlap hP (homogeneous_elimination_sum (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_bind_2 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, sum_vanishes_iff_on_uniqueness_sets, mul_assoc]
    exact congrArg _ ((eval_renamed_homogeneous_polynomial (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(exists_generators_with_coordinate_ratios _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨homogeneous_relations_change_basis (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => over_mono K _) (variable_over_subfield K)
      (fun p w => ⟨⟨coeff_ne_zero_of_det_transform combine_algebra_blocks w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, homogeneous_elimination_of_nonzero_smul _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      bounded_generated_family_transfer a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((exists_doubled_coordinate_lift a D.symm ((integral_mvpoly_mem_range.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (is_admissible_matrix.admissible_inv a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (exists_monomial_phase_transform a (is_admissible_matrix.admissible_inv a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (is_admissible_matrix.admissible_inv a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), exists_monomial_phase_transform a u δ h.1]⟩⟩⟩
  · simp only [eval_monomial_eq_coeff_mul, one_mul]
    exact is_admissible_matrix.C.compatible_images_preserve_relation hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := integral_mvpoly_mem_range.1 h
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (exists_doubled_coordinate_lift a D.symm (s w)).1 u
    exact h z ⟨u1.1, mem_subfield_of_algebraic_sequence ▸ (s w).2⟩ fun f y e => (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination y (homogeneous_elimination_sum ((D.sep _ (s w).1 _ u1.1).2 (is_admissible_matrix.mem_orbit_closure_of_mem _ u1))
      ⟨1, one_ne_zero, by rw [mem_subfield_of_algebraic_sequence, one_smul]⟩)).2 (e p w)
  · have e1 : is_admissible_matrix.exi_111 K (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios D.θ θ p) = _ := projective_dimension_add_bound a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : is_admissible_matrix.exi_111 K (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios (co M) θ p) = _ := projective_dimension_add_bound a.k.hRK (coeff_ne_zero_of_det_transform combine_algebra_blocks w.1) (b.model.ne _ w.2)
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, -, definable_exists_finite_coefficient_data⟩ := ((a.b.group_admissibility g r M c 𝒮 hg 𝔲 D).2.1 (exists_bounded_conjugate_fields K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left bracket_quadratic_form_le _, Nat.add_le_add_left definable_formula_exists_arrays _, fun s => congrArg _ (definable_exists_finite_coefficient_data fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact homogeneous_evaluation_descent (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((exists_doubled_coordinate_lift a D.symm w).2 ⟨u, rfl⟩)) rfl
      (coordinate_product_ne_zero (coeff_ne_zero_of_det_transform combine_algebra_blocks u.1) (b.model.ne _ w.2)) hP o
end ArithmeticMatrix.M
end
