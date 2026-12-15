import P.ArithmeticImageAnalyticLocus_M78784
import P.NoetherianHeightReduction_M36713

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial differentiable_function_integral_estimate.subfield_descent
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem admissibility_of_siegel_coordinates (pair_eq_code_of_equality : SiegelCoordinateHypotheses) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (pu : annihilator_analytic_continuation) (tr : analytic_derivative_condition_23)
    (evr_100 : vector_submodule_of_matrix) (hb : admissible_weight) (local_congruence_of_intertwining : is_admissible_matrix.uniform_valuative_condition) (period_lattice_transform : valuation_family_scalar_condition) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) {g r M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (G : Num_100 g M c 𝒯) (is_compatible_lie_extension : 0 < N) (exists_monic_division_degree_bound : N ∣ M) (D : dist_le_of_observable_family_close g r M ⊥)
    (sp : F.Spec (theta_coordinate_value_pow_four_transform g r) D.θ D.is_subalgebra_orbit_image D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (GermExpressionBound (g + r))}
    (h1 : ∀ γ ∈ Γ, laurent_series_compatible γ) (hN : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family = F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) ∧ coordinate_descent_condition (theta_coordinate_value_pow_four_transform g r) (theta_coordinate_value_pow_four_transform g r) (co M) (scaled_from_cols_weight_le (N : ℚ)⁻¹)
      D.is_subalgebra_orbit_image (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) (witt_lift_equivalence Γ) {Y | ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ Y = analytic_sequence_of_auxiliary_hypotheses 𝔥 T} := by
  have H : WeightedAutomorphyFactor := ⟨pair_eq_code_of_equality.matrix_nondegenerate, pair_eq_code_of_equality.binary_map_property_1, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩
  have hΓ : germ_subgroup_condition Γ := ⟨h1, N, is_compatible_lie_extension, hN⟩
  have hM : 0 < M := G.field_tower_polynomial_criterion.1
  have s0 := D.symm
  have combine_algebra_blocks := hb g r M c 𝒯 G
  obtain ⟨⟨h_arg_14064, md'⟩, -⟩ := local_congruence_of_intertwining g r M c 𝒯 G
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have ist_101 := scale_inverse_cancel (g := g) (r := r) (inv_mul_cancel₀ n)
  have ite_101 := scale_inverse_cancel (g := g) (r := r) (mul_inv_cancel₀ n)
  have cont_diff_at_smul_fderiv_apply := fun t T (h : T ∈ theta_coordinate_value_pow_four_transform g r) => (H.scalar_pullback_properties t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), bounded_doubled_coordinates g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  have aeval_tower_eq_eval_map : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family = F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) := (funext fun W => propext (by
    have := ((period_lattice_transform g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((core_condition_22 g r).2.2 T (combine_coordinate_families cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [extend_matrix_subspace] using h
    simpa [idempotent_glue_mul] using t))
  obtain ⟨-, e2, -⟩ := matrix_differential_condition_transfer aeval_tower_eq_eval_map D.is_subalgebra_orbit_image
  have affine_lie_morphism_of_torsion_fixed : ∀ δ ∈ iterated_ratio_analytic_criterion g r M, ∃ γ ∈ Γ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, scaled_from_cols_weight_le (N : ℚ)⁻¹ (arithmeticAction_1 γ.1 T) = arithmeticAction_1 δ.1 (scaled_from_cols_weight_le (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : GermExpressionBound (g + r), laurent_series_compatible δ → congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, scaled_from_cols_weight_le (N : ℚ)⁻¹ (arithmeticAction_1 γ.1 T) = arithmeticAction_1 δ.1 (scaled_from_cols_weight_le (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.admissible_on_group (k (scaled_corrections_mem_valuation_subring.congruent_of_dvd (exists_monic_division_degree_bound.mul_left 2) (H.projection_eq_of_decomposition d ▸ h))), fun T t => H.matrix_relation_of_modular_compatibility is_compatible_lie_extension d e t⟩
    intro δ hδ
    rcases (combine_algebra_blocks.symplectic_phase_eq δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((combine_algebra_blocks.mem δ).1 hδ).1 h
    · let m : GermExpressionBound (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (algebraic_descent_of_valuation_tests (m * δ).1 - 1) i j = -(algebraic_descent_of_valuation_tests δ.1 - -1) i j := by
          simp [m, algebraic_descent_of_valuation_tests]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.siegel_arithmetic_action_mul (fun j => j.elim0) (fun j => j.elim0) (cont_diff_at_smul_fderiv_apply _ T t), arithmetic_action_block_formula m.1,
        show exists_derivation_over_algebraic_extension m.1 = -1 by rw [← scaled_corrections_mem_valuation_subring.extension_map_one, ← scaled_corrections_mem_valuation_subring.derivation_matrix_neg]]
      exact ((H.exists_square_decomposition_of_quartic _).2.2.1 _).2
  have group_action_of_lie_data : ∃ S : Set (GermExpressionBound (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ exists_base_coordinates_of_galois_stable_line H fun T => co M (scaled_from_cols_weight_le (N : ℚ)⁻¹ T) := by
    obtain ⟨S, complexity_functional_splitting, exists_finite_level_representatives⟩ := exists_theta_addition_numerator (g := g) (r := r) (N * N) (Nat.mul_pos is_compatible_lie_extension is_compatible_lie_extension) laurent_series_compatible
    obtain ⟨S', rp'⟩ := combine_algebra_blocks.fin
    have : ∀ δ : GermExpressionBound (g + r), ∃ γ : GermExpressionBound (g + r), laurent_series_compatible δ → laurent_series_compatible γ ∧
        ∀ T ∈ theta_coordinate_value_pow_four_transform g r, scaled_from_cols_weight_le (N : ℚ)⁻¹ (arithmeticAction_1 γ.1 T) = arithmeticAction_1 δ.1 (scaled_from_cols_weight_le (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : laurent_series_compatible δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.admissible_on_group, fun T t => H.matrix_relation_of_modular_compatibility is_compatible_lie_extension d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine exists_finite_coset_representatives (complexity_functional_splitting.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := exists_finite_level_representatives γ (hΓ.1 γ m)
    have valuation_bound_polynomial_eval := laurent_series_compatible.mul (laurent_series_compatible.exi_104 b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop is_compatible_lie_extension valuation_bound_polynomial_eval d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨laurent_series_compatible.mul (laurent_series_compatible.exi_104 (hu δ' y).1) valuation_bound_polynomial_eval, fun T t => ?_⟩
    have t1 := H.aeval_mem_valuation_subring_2 (laurent_series_compatible.exi_104 (hu δ' y).1) (H.aeval_mem_valuation_subring_2 valuation_bound_polynomial_eval t)
    have := (hu δ' y).2 _ t1
    rw [(H.eval_fixed_of_mem (hu δ' y).1 (H.aeval_mem_valuation_subring_2 valuation_bound_polynomial_eval t)).1, k T t] at this
    have q := ((combine_algebra_blocks.mem _).1 w).2 _ (cont_diff_at_smul_fderiv_apply (N : ℚ)⁻¹ T t)
    rwa [H.siegel_arithmetic_action_mul p (laurent_series_compatible.exi_104 y) (cont_diff_at_smul_fderiv_apply _ T t), this, (H.eval_fixed_of_mem y (cont_diff_at_smul_fderiv_apply _ _ t1)).2, ← H.siegel_arithmetic_action_mul valuation_bound_polynomial_eval (laurent_series_compatible.exi_104 (hu δ' y).1) t] at q
  obtain ⟨e, e0, theta_valuation_criterion⟩ := wt H pair_eq_code_of_equality.siegel_coordinate_condition G.field_tower_polynomial_criterion (θ := fun T => co M (scaled_from_cols_weight_le (N : ℚ)⁻¹ T)) fun T t x => by
    rw [coeff_none_eq_eval evr_100 (cont_diff_at_smul_fderiv_apply _ T t), (H.scalar_pullback_properties _ t).2.1]
  have s1 : ∀ S', D.is_subalgebra_orbit_image S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ Y = analytic_sequence_of_auxiliary_hypotheses 𝔥 T}, S' = up (theta_coordinate_value_pow_four_transform g r) (co M) (scaled_from_cols_weight_le (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨h_arg_9587, x, y⟩ := analytic_sequence_scaled_block H core_condition_22 pu N a
      refine ⟨_, ⟨h_arg_9587, _, x, rfl⟩, ?_⟩
      rw [coordinate_image_under_embedding H combine_algebra_blocks fun T t => cont_diff_at_smul_fderiv_apply _ T t.1, ← y, Set.image_image]
      simp only [ist_101, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨h_arg_9587, x, y⟩ := analytic_sequence_scaled_block H core_condition_22 pu (N : ℚ)⁻¹ a
      exact ⟨h_arg_9587, _, x, u0 _, by rw [coordinate_image_under_embedding H combine_algebra_blocks fun T t => cont_diff_at_smul_fderiv_apply _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (pair_eq_code_of_equality.coefficient_norm_1 g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (core_condition_22 g r).2.1
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := hp _ (H.pow_mul_mem_of_span_mul_le hτ 0 isSymm_zero)
  refine ⟨aeval_tower_eq_eval_map, noetherian_height_reduction pair_eq_code_of_equality.symplectic_shift pair_eq_code_of_equality.level_subgroup_1 tr (a := fun γ : GermExpressionBound (g + r) => arithmeticAction_1 γ.1) (Γ := Γ) (σ := scaled_from_cols_weight_le (N : ℚ)⁻¹) (R := witt_lift_equivalence Γ)
    (pair_eq_code_of_equality.siegel_finiteness _ _ _ _ _ md').1 (e2 (pair_eq_code_of_equality.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ D.model sp).1) md'.ne
    (cont_diff_at_smul_fderiv_apply _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩)
    (fun T t => ⟨scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic T, fun γ a => ⟨H.aeval_mem_valuation_subring_2 (hΓ.1 γ a) t, fun δ b => H.siegel_arithmetic_action_mul (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => closed_transform_of_automorphy H evr_100 combine_algebra_blocks hM exists_monic_division_degree_bound (hΓ.1 γ a) h)
    (group_action_of_lie_data.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ Y = analytic_sequence_of_auxiliary_hypotheses 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'⟩
  · obtain ⟨δ, x, y⟩ := combine_algebra_blocks.sep _ (cont_diff_at_smul_fderiv_apply _ p a) _ (cont_diff_at_smul_fderiv_apply _ q b) h
    obtain ⟨γ, u, w⟩ := affine_lie_morphism_of_torsion_fixed δ x
    exact ⟨γ, u, by rw [← ite_101 q, y, ← w p a, ite_101]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have exists_uniform_adjoint_residual_bound : PositiveTraceInvolution Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [exists_uniform_adjoint_residual_bound γ a T t, h, mul_zero]⟩
    have w := period_function_pow monodromy_univ (d := 0) (map_mem_period_space (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (scaled_from_cols_weight_le N))
      (fun μ _ f h => (h.scaled_from_cols_weight_le H N).analytic_sequence_of_auxiliary_hypotheses trivial)
      (Submodule.sum_mem _ fun μ m => (fourier_jacobi_of_holomorphic H G hΓ (hf μ m)).analytic_sequence_of_auxiliary_hypotheses trivial)) e
    generalize ∑ μ ∈ s, f μ = F at exists_uniform_adjoint_residual_bound w
    have := exists_prime_le_of_derivative_det_not_mem (σ := scaled_from_cols_weight_le (N : ℚ)⁻¹) (cont_diff_at_smul_fderiv_apply _) (automorphy_of_proportional_coordinates evr_100 symplectic_comparison_of_auxiliary_bounds G combine_algebra_blocks w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := combine_algebra_blocks.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := affine_lie_morphism_of_torsion_fixed δ x
      have mixed_anticommutator_eq_scaled_delta := y _ (cont_diff_at_smul_fderiv_apply N T t)
      rw [ist_101] at mixed_anticommutator_eq_scaled_delta
      have := theta_valuation_criterion γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((combine_algebra_blocks.mem δ).1 x).2 _ (cont_diff_at_smul_fderiv_apply _ T t)) _ (cont_diff_at_smul_fderiv_apply N T t) s
        (by rw [mixed_anticommutator_eq_scaled_delta, ist_101, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← mixed_anticommutator_eq_scaled_delta, ite_101, exists_uniform_adjoint_residual_bound γ u _ (cont_diff_at_smul_fderiv_apply N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [cont_diff_at_smul_fderiv_apply _ T t, ite_101, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := period_function_pow constant_monodromy_subspace_conditions (d := 0) (homogeneous_eval_family constant_monodromy_subspace_conditions (d := 0) (x := fun T => co M (scaled_from_cols_weight_le (N : ℚ)⁻¹ T))
      (fun x => ((fourier_jacobi_of_coordinates H evr_100 G combine_algebra_blocks x).scaled_from_cols_weight_le H _).analytic_sequence_of_auxiliary_hypotheses (algebraic_coordinates_square_smul _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := automorphy_bound_of_finite_cosets H G.field_tower_polynomial_criterion hΓ.1 group_action_of_lie_data constant_monodromy_subspace_conditions (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : HomogeneousEliminationData (co M (scaled_from_cols_weight_le (N : ℚ)⁻¹ T)) (co M (scaled_from_cols_weight_le (N : ℚ)⁻¹ (arithmeticAction_1 γ.1 T))) := m.2 T t
      have := scaled_corrections_mem_valuation_subring.eval_homogeneous_mul_2 hP (RingHom.id ℂ) s (co M (scaled_from_cols_weight_le (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← theta_valuation_criterion γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.gram_form_eq_quadratic_of_sum H pair_eq_code_of_equality.siegel_matrix_condition G.field_tower_polynomial_criterion (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨h_arg_9587, x, y⟩ := arithmetic_image_analytic_locus H pair_eq_code_of_equality.siegel_group_condition linear_independence_eq (hΓ.1 γ m) a; ⟨h_arg_9587, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (core_condition_22 g r).2.2 T t.1
    obtain ⟨h_arg_9587, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨h_arg_9587, T, a, rfl⟩, by rw [(x h_arg_9587 a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((core_condition_22 g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end is_admissible_matrix.subfield_descent
