import P.UniformMatrixEstimateOfArithmetic_M83979

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Module Matrix Metric Filter Topology
open is_admissible_matrix (ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}

open is_admissible_matrix SiegelGeometry Complex in
theorem exists_admissible_period_representative (a : EmbeddingWeightHypotheses) (hu : galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {𝔥 : SiegelGeometry.Lie (g + r)} {T₀ : WittCoordinateLift (g + r)} (h : is_admissible_matrix.lie_subspace_compatible 𝔥 T₀) : is_admissible_matrix.lie_subspace_compatible (bounded_doubled_coordinates g 𝔲 ⊔ 𝔥) T₀ ∧
    ∀ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲 ⊔ 𝔥) T₀, ∃ T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T₀, T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T' := by
  have l := a.l
  obtain ⟨a1, -, a3, -⟩ := l.scalar_field_condition g r
  have nm := le_normalizer_of_rational_blocks l 𝔲 h.2.1
  refine ⟨(((l.analytic_continuity_2 g r _ _ (((l.module_condition_1 g r).2.2 _ h.1).2.2.2.2.2 𝔲 hu).2.1).2.2.2.1 _ h).2.2.2.2 nm).1, fun T w => ?_⟩
  have hT := w.1
  obtain ⟨h_arg_9587, e⟩ : ∃ h_arg_9587 : SiegelGeometry.Lie (g + r), h_arg_9587.toSubmodule = (bounded_doubled_coordinates g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((bounded_doubled_coordinates g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : bounded_doubled_coordinates g 𝔲 ⊔ 𝔥 ≤ h_arg_9587 := sup_le (fun _ h => e.ge (Submodule.mem_sup_left h)) fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, Y', y2, h_le_4472⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g 𝔲) ⊔ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show is_admissible_matrix.toC (a + b) = is_admissible_matrix.toC a + is_admissible_matrix.toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) (mem_complexification_mono l1 w.2))
  have z : ∀ t (S S' : IteratedIdealBounds r ℂ), bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S + t • bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S' = bounded_aeval_of_common_denominator 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, evr_100, rfl⟩ : ∃ S : IteratedIdealBounds r ℂ, S.IsSymm ∧ Y = bounded_aeval_of_common_denominator 0 0 0 S := by
    clear h_le_4472
    induction mixed_anticommutator_eq_scaled_delta using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
        simp [is_admissible_matrix.toC, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (l.continuous_group_condition g r).2.1 _ hT.2 (elliptic_quotient_parameter T) _ (((l.continuous_group_condition g r).1 T hT).2.1.add (evr_100.smul (I / 2)))
  have curve_point_bound_of_auxiliary_bounds := (l.analytic_matrix_condition_20 g r _ c1).2.2.1
  rw [c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at curve_point_bound_of_auxiliary_bounds
  have valuation_extension_of_approximation := curve_point_bound_of_auxiliary_bounds.trans (Eq.trans (by simp [local_component_lifting]) ((congrArg (· + (-1 : ℂ) • bounded_aeval_of_common_denominator 0 0 0 S) (l.analytic_matrix_condition_20 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [valuation_extension_of_approximation, add_sub_right_comm, ← h_le_4472]; simpa using y2⟩, hT, by rw [valuation_extension_of_approximation]; simpa using mixed_anticommutator_eq_scaled_delta⟩

theorem exists_common_number_field_1 (x : B.P r) : B.image_kernel_factorizations x ∘ (B.e ∘ .inr) = x.2 := funext fun i => frame_right_apply i
theorem mem_product_bot_iff {𝔩 : SiegelGeometry.Lie (g + r)} {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ analytic_sequence_of_auxiliary_hypotheses (𝔩, bilinear_operation_bound (B.e ∘ .inr) ⊥) x ↔ z.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have e : (B.image_kernel_factorizations z - B.image_kernel_factorizations x) ∘ (B.e ∘ .inr) = z.2 - x.2 := by rw [← exists_common_number_field_1 z, ← exists_common_number_field_1 x]; rfl
  refine ⟨fun u => ?_, fun u => ⟨image_mem_iff_of_transform ⟨w.1, u ▸ h.2⟩, mem_pullback_iff_comp.2 (by rw [e, u, sub_self]; exact zero_mem _)⟩⟩
  have := mem_pullback_iff_comp.1 u.2
  rw [e] at this
  exact sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le this)

theorem matrix_filter_of_arithmetic_compatibility (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_affine_fourth_power_repr : dyadic_bound_prod_subadditivity) (period_lattice_transform : arithmetic_height_compatibility) (local_congruence_of_intertwining : arithmetic_degree_compatibility) (al : arithmetic_polynomial_degree_condition_2) : indexed_regular_condition := by
  intro g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (period_lattice_transform g) (al g)) (ThresholdIndexedPath.eve_100 (local_congruence_of_intertwining g) (uniform_matrix_estimate_of_arithmetic a polynomial_bound_of_canonical_heights period_lattice_transform al g)))
    (ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (a.a.admissible_metric_condition g))) ?_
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
