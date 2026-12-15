import P.ArithmeticCompatibility_M13139
import P.ExistsCommonNumberField_M07358

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Module Matrix Metric Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
theorem _root_.AlgebraicPolynomials.uniform_matrix_estimate_of_arithmetic {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (period_lattice_transform : AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1) : AlgebraicPolynomials.uniform_representation_condition infinite_place_bounds_1 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, lie_subspace_compatible l x →
    matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧ dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) = dyadic_quadratic_valuation_bound l x := fun g =>
  differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (period_lattice_transform g) (al g)) (lb.multiadditive_extension g)) fun M _ ⟨⟨period_lattice_transform, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := funext fun W => propext
      ((((period_lattice_transform r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := is_admissible_matrix.N.closed_subset c u
        obtain ⟨v1, v2⟩ := (mem_product_bottom_iff a polynomial_bound_of_canonical_heights 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.module_condition_1 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [is_admissible_matrix.extend_matrix_subspace] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [is_admissible_matrix.idempotent_glue_mul]) v2]))
    have e1 : matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := by unfold SiegelGeometry.F.matrix_domain_condition; rw [e]
    have e2 : dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := by unfold SiegelGeometry.F.dim SiegelGeometry.F.exists_convex_interpolation_data; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (doubled_bot_le a _)
end ArithmeticMatrix
end
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Module Matrix Metric Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
theorem _root_.AlgebraicPolynomials.matrix_filter_of_arithmetic_compatibility {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_affine_fourth_power_repr : dyadic_bound_prod_subadditivity) (period_lattice_transform : AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1) (local_congruence_of_intertwining : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1) : AlgebraicPolynomials.indexed_regular_condition infinite_place_bounds_1 := by
  intro g
  refine differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (period_lattice_transform g) (al g)) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (local_congruence_of_intertwining g) (AlgebraicPolynomials.uniform_matrix_estimate_of_arithmetic lb a polynomial_bound_of_canonical_heights period_lattice_transform al g)))
    (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (lb.as g))) ?_
  rintro M M0 ⟨⟨⟨period_lattice_transform, al⟩, local_congruence_of_intertwining, a0⟩, ⟨c, h_arg_14064, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ coordinate_condition_comp off_diagonal_entry_eq_zero T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨h_arg_11399, m₀⟩, period_lattice_transform, -⟩ := period_lattice_transform r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (local_congruence_of_intertwining r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => off_diagonal_entry_eq_zero ?_
  have hp := is_admissible_matrix.N.closed_subset hV coordinate_condition_comp
  obtain ⟨c₀, hc⟩ := ((a.b.adm_100 g r M c h_arg_14064 hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := is_admissible_matrix.N.exists_local_witt_lift a.l hT₁ (P := fun Z => is_admissible_matrix.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((is_admissible_matrix.N.eventually_ne_of_injective_fderiv (is_admissible_matrix.N.differentiable_coordinate_germ a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact is_admissible_matrix.mem_analytic_sequence_of_transform _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, tez_100, -, analytic_tensor_entry, invariant_period_coefficient⟩ := is_admissible_matrix.N.analytic_coordinate_germ_bound a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (is_admissible_matrix.N.differentiable_coordinate_germ a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have le_one_sub_inv_mul := a3 1 _ (add_le_mul_add_div _ h2) fun j => (invariant_period_coefficient fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [exists_intermediate_field_with_indep_generators, exists_generators_with_coordinate_ratios, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 le_one_sub_inv_mul
  have number_field_pair_height : B.E.lie_subspace_compatible (bilinear_operation_bound (B.e ∘ .inr) ⊥) (B.image_kernel_factorizations (T₁ 0, y)) := (finite_witnesses_comp_inr B.prod_map_permuted_ratio).exists_spanning_field_generators (image_mem_iff_of_transform hp) (by rw [exists_common_number_field_1]; exact bot_lie_subspace_properties hp.2)
  have n : lie_subspace_compatible (B := B) (𝔩, bilinear_operation_bound (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, number_field_pair_height⟩
  have iterate_two_pow_le_ack := (exists_affine_fourth_power_repr g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : RootCorootAxioms B.D.n)) (funext fun i => (frame_right_apply i).symm))).2
  rw [quadratic_valuation_bot] at iterate_two_pow_le_ack
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := a0 _ _ n
  have hlo_145 : W = mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (B := B) (𝔩, bilinear_operation_bound (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.symplectic_shift _ _ _ (a.G.f.siegel_finiteness _ _ _ _ _ m₀).1).2.2.2.2 W tez_100).2 _ map_zeta_ratio_inv_action
      ((analytic_tensor_entry _ map_zeta_ratio_inv_action.1 fun t h => mem_orbit_closure_of_mem ((mem_product_bot_iff hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at iterate_two_pow_le_ack
    omega
  have h_mem_587 := hlo_145.ge.trans (analytic_tensor_entry V (((period_lattice_transform ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := exists_admissible_period_representative a 𝒟.symm a1
  have n' : lie_subspace_compatible (B := B) (is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ⊔ 𝔩, bilinear_operation_bound (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, number_field_pair_height⟩
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := al _ _ n' le_sup_left
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, bracket_quadratic_form_le, mem_orbit_closure_of_mem shifted_commutator_sandwich_eq_zero, fun z hz => ?_, not_lt.1 fun lt => t2 (mul_pow_add_sq_le _ _ mem_subfield_of_algebraic_sequence.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have prime_parameter_2 := is_admissible_matrix.N.closed_subset bracket_quadratic_form_le.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (mem_product_bot_iff hp).1 v
    obtain ⟨Z, v3, le_mul_pow_succ_of_div_le⟩ := s2 _ v1
    have int_109 : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact is_admissible_matrix.N.mem_of_closed_of_elimination hV (h_mem_587 (mem_orbit_closure_of_mem ((mem_product_bot_iff (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) prime_parameter_2
      ((sep _ int_109 z prime_parameter_2).2 ⟨γ, i, δ, d, z₁, (mem_product_bottom_iff a polynomial_bound_of_canonical_heights 𝒟.symm int_109).2 ⟨le_mul_pow_succ_of_div_le, v2⟩, e⟩)
  · refine ((scaled_product_le_scaled_sq _ mem_subfield_of_algebraic_sequence).2.2.2.2 ?_ ((mem_product_bot_iff (z := (T t, y)) hp).2 ⟨is_admissible_matrix.auxiliary_set_mono le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), triple_sub_one_mul_eq_zero]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, dot_product_singleton_words⟩ := congruence_preserves_membership height_bound_of_valuation_bounds l1 𝒟.symm (is_admissible_matrix.germ_computable_of_mem a.l i) (generated_le_of_subset x₀.lv _ h3 d) (mul_106 v)
    have mixed_anticommutator_eq_scaled_delta := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have h_le_4472 := (ad_mul_vec_eq_inclusion_mul_ad_mul_projection z₁ v).2.2.2 𝔲 le_sup_left
    have distinguished_value_2 := (((((l1 g r B).2 _ _).2 (scaled_product_le_scaled_sq _ (nm _ hp)).1).2.2.2 _ mem_subfield_of_algebraic_sequence).2.2.1)
    rw [inf_eq_right.2 (show ((is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), triple_sub_one_mul_eq_zero] at distinguished_value_2
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ mixed_anticommutator_eq_scaled_delta y2 dot_product_singleton_words h_le_4472 distinguished_value_2 definable_formula_exists_arrays
end ArithmeticMatrix
end
