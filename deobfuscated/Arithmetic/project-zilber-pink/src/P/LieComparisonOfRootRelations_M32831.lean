import P.CommutingNilpotentDerivationReduction_M72185
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem inverse_eq_neg_parameters (dot_product_singleton_words : matrix_translation_half_bound) (b : is_projective_tensor_power g r ℚ) (s : IteratedIdealBounds r ℚ) : (rel_index_bound_and_finite_cover 1 b s)⁻¹ = rel_index_bound_and_finite_cover 1 (-b) (-s) := Matrix.inv_eq_right_inv (by
  rw [(((dot_product_singleton_words g r).1 ℚ).2.2 1 (one_mem _) b s).2.1, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, add_neg_cancel,
    block_sum_eq_reindex_1, map_neg, bilinear_self_eq_zero, neg_zero, smul_zero, add_zero]
  exact ((dot_product_singleton_words g r).1 ℚ).2.1)
theorem inv_eq_eval_double (dot_product_singleton_words : matrix_translation_half_bound) (b : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm) :
    rel_index_bound_and_finite_cover 1 b s * quotient_curve_label g r * (rel_index_bound_and_finite_cover 1 b s)⁻¹ = bounded_aeval_of_common_denominator 1 0 b ((2 : ℚ) • s) := by
  rw [quotient_curve_label, affine_matrix_action_formula dot_product_singleton_words (one_mem _) b hs]
  simp only [Matrix.mul_zero, zero_add, one_smul, pairing_eq_zero_of_orthogonal, mul_one]
theorem symmetric_transform_components (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (b : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ}
    (hs : s.IsSymm) : local_component_lifting (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b s) T) = local_component_lifting T ∧ elliptic_quotient_parameter (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b s) T) = elliptic_quotient_parameter T + exists_positive_trace_ratio b ∧
      is_semisimple_ad_of_commuting (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b s) T) = is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (elliptic_quotient_parameter T)) := by
  obtain ⟨a1, a2, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  have a3 := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T) a2).2.2.2.2 1 (one_mem _) b s hs
  rw [show field_range_le_of_ratios_generate _ _ _ = T from a1, ((exists_square_decomposition_of_quartic g).2.2.1 _).1, show toR (1 : upper_half_plane_relation g ℚ) = 1 from
    Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul] at a3
  have le_one_sub_inv_mul := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T + exists_positive_trace_ratio b) _ (a2.add (((hs.map Rat.cast).add ((transpose_bilinear_operation (exists_positive_trace_ratio b) (elliptic_quotient_parameter T) m1).smul
    (2 : ℝ)⁻¹)).map ofReal))).2
  rw [a3]
  exact ⟨le_one_sub_inv_mul.1, le_one_sub_inv_mul.2.1, le_one_sub_inv_mul.2.2.1⟩
theorem lie_subspace_compatibility_transfer_1 (dot_product_singleton_words : matrix_translation_half_bound) (linear_independence_eq : analytic_continuity_condition_11) {𝔨 𝔩 : Lie (g + r)} {b : is_projective_tensor_power g r ℚ} {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm)
    (c : RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 b s) 𝔨 𝔩) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    (lie_subspace_compatible 𝔩 T → lie_subspace_compatible 𝔨 (upper_half_plane_action (rel_index_bound_and_finite_cover 1 (-b) (-s)) T)) ∧ (SmallRangeSequence 𝔩 T → SmallRangeSequence 𝔨 (upper_half_plane_action (rel_index_bound_and_finite_cover 1 (-b) (-s)) T)) :=
  have h := ((linear_independence_eq g r _ (group_condition_of_symmetric dot_product_singleton_words (one_mem _) (-b) hs.neg)).2.2.2 𝔩 𝔨
    (inverse_eq_neg_parameters dot_product_singleton_words b s ▸ rational_and_local_matrix_data_symm (is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words (one_mem _) b hs)) c)).2.2 T hT
  ⟨h.1, h.2.1⟩
theorem cover_bound_action (dot_product_singleton_words : matrix_translation_half_bound) {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) : ∃ (γ₀ : GermExpressionBound g) (b : is_projective_tensor_power g r ℚ) (s : IteratedIdealBounds r ℚ),
    exists_derivation_over_algebraic_extension γ₀.1 ∈ symplecticGroup (Fin g) ℚ ∧ s.IsSymm ∧ exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) b s := by
  obtain ⟨h1, γ₀, -, -, h2, -⟩ := (dot_product_singleton_words g r).2.2.1 γ h
  obtain ⟨γ', h3, b, s, hs, e⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 h1
  obtain rfl : exists_derivation_over_algebraic_extension γ₀.1 = γ' := by
    rw [← (((dot_product_singleton_words g r).1 ℚ).2.2 γ' h3 b s).1, ← e, h2]
    rfl
  exact ⟨γ₀, b, s, h3, hs, e⟩
theorem rational_approximation_pair_bound (x y : is_projective_tensor_power g r ℤ) : int_matrix_cast ℚ (yᵀ * J (Fin g) ℤ * x - xᵀ * J (Fin g) ℤ * y) = bilinear_operation_bound (rational_box_approximation_of_definable_1 ℚ x) (rational_box_approximation_of_definable_1 ℚ y) := by
  rw [map_sub, bilinear_operation_bound, ← map_symplectic_matrix_2 ℚ]
  exact congrArg₂ _ ((matrix_extension_mul ℚ _ _).trans (congrArg (· * _) (matrix_extension_mul ℚ _ _)))
    ((matrix_extension_mul ℚ _ _).trans (congrArg (· * _) (matrix_extension_mul ℚ _ _)))
theorem matrix_product_entry_bound {x y : is_projective_tensor_power g r ℝ} {X Y : ℝ} (h : ∀ i j, |x i j| ≤ X) (h' : ∀ i j, |y i j| ≤ Y) (i j) :
    |bilinear_operation_bound x y i j| ≤ 2 * (Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (X * Y))) := by
  have blo_104 : ∀ i j, |J (Fin g) ℝ i j| ≤ 1 := fun i j => by
    rw [← map_symplectic_matrix_2 ℝ]
    show |((J (Fin g) ℤ i j : ℤ) : ℝ)| ≤ 1
    exact_mod_cast abs_symplectic_entry_le_one_1 i j
  exact (abs_sub _ _).trans ((add_le_add (abs_matrix_mul_le_card_mul (abs_matrix_mul_le_card_mul (A := yᵀ) (fun i j => h' j i) blo_104) h i j)
    (abs_matrix_mul_le_card_mul (abs_matrix_mul_le_card_mul (A := xᵀ) (fun i j => h j i) blo_104) h' i j)).trans_eq (by ring))

theorem first (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (g r : ℕ) : ∃ f, Poly f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : GermExpressionBound (g + r)) N, laurent_series_compatible γ → RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔥 𝔪 → finite_index_span_condition 𝔪.toSubmodule N → SmallRangeSequence 𝔥 T →
      ∃ (z : ℤ) (v : is_projective_tensor_power g r ℤ) (S : IteratedIdealBounds r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ bounded_aeval_of_common_denominator (z : ℚ) 0 (rational_box_approximation_of_definable_1 ℚ v) (rational_box_approximation_of_definable_1 ℚ S) ∈ 𝔥 := by
  obtain ⟨f, pf, hf⟩ := exists_polynomial_index_bound (block_submodule (g := g) (r := r) m1 ⊤ ⊥ ⊤)
  refine ⟨_, (pf.comp (local_estimate_polynomial (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)))).add (.const 1), fun 𝔥 𝔪 T γ N hγ exists_alg_equiv_of_fixed_values hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(parameters_eq_of_evaluation_eq _ 0 _ 0 (rational_box_approximation_of_definable_1 ℚ 0) 0 (rational_box_approximation_of_definable_1 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (int_matrix_cast ℚ).map_zero, (int_matrix_cast ℚ).map_zero⟩, denominator_at_zero m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := cover_bound_action dot_product_singleton_words hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := analytic_compatibility g r T hA.1
  have bracket_quadratic_form_le := group_condition_of_symmetric dot_product_singleton_words (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := exists_local_matrix_data_1 (is_unit_det_of_group_condition bracket_quadratic_form_le) 𝔥
  obtain ⟨v, S, h3, -⟩ := adjoin_generator_comparison m1 dot_product_singleton_words (one_mem _) v₀ h1 hA.2.1 c1 (((core_condition_22 g r).2.2 _ ((number_field_polynomial_data_2 g r T hA.1).2.2.2 _ bracket_quadratic_form_le).1).2.1 𝔨
    ((((linear_independence_eq g r _ bracket_quadratic_form_le).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, exists_alg_equiv_of_fixed_values, e, affine_matrix_action_formula dot_product_singleton_words h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (block_normal_form_of_finite_span hm)) (entryLinearMap ℚ ℚ (spe_100 g r (.inr (.inr ⟨0, hr⟩))) (spe_100 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (mem_submodule_iff_exists m1).1 hB'.2
      obtain ⟨v, S, evr_100, blm_100, -⟩ := adjoin_generator_comparison m1 dot_product_singleton_words h0 b hs hA.2.1 (e ▸ exists_alg_equiv_of_fixed_values) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at evr_100 blm_100
      rw [← e, e1, inverse_matrix_mul_self, exists_derivation_over_algebraic_extension, exists_derivation_over_algebraic_extension, ← matrix_extension_mul, ← matrix_extension_mul] at blm_100
      have t1 := (diagonal_entry_eq_const t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, relation_term_family ℤ (γ⁻¹.1 * B * γ.1), lower_block_projection_1 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (lie_block_vector_projection t 0 v S).symm.trans (congrArg (relation_term_family ℚ) blm_100), (lie_block_lower_projection t 0 v S).symm.trans (congrArg (lower_block_projection_1 ℚ) blm_100)] at evr_100
      exact evr_100) _ ⟨h3, (mem_submodule_iff_exists m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((diagonal_entry_eq_const _ _ _ _ _).symm.trans h4)

theorem exists_conjugate_finite_index_submodule {𝔩 : Lie (g + r)} {N : ℕ} (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (h : PolynomialExpressionBound 𝔩 N) :
    ∃ γ 𝔪, laurent_series_compatible γ ∧ RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 𝔪 ∧ finite_index_span_condition 𝔪.toSubmodule N := by
  obtain ⟨γ, h1, h2⟩ := h
  have hu := SymplecticGroup.symplectic_det ((exists_square_decomposition_of_quartic _).2.1 γ).1
  obtain ⟨𝔪, c⟩ := exists_local_matrix_data_1 hu 𝔩
  refine ⟨γ, 𝔪, h1, c, fun A hA => ?_⟩
  rw [← conjugation_inverse_cancel hu A] at hA ⊢
  refine Submodule.span_le (p := (Submodule.span ℚ _).comap (lie_expression_transform (exists_derivation_over_algebraic_extension γ.1))) |>.2 ?_ (h2 ((c _).2 hA))
  rintro A ⟨a1, B, a2, a3⟩
  exact Submodule.subset_span ⟨(c _).1 a1, B, a2, a3.trans (congrArg _ (inverse_matrix_mul_self γ).symm)⟩

theorem lie_comparison_of_root_relations (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (determinant_product_equations_of_pos : binary_relation_polynomials) (det_102 : obs_100) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound)
    (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) : differential_function_space := by
  intro g r c hc
  obtain ⟨sum_range_mul_projector, pp, hp⟩ := commuting_nilpotent_derivation_reduction l1 exists_square_decomposition_of_quartic count_le_succ_height_mul_pi s1 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos det_102 m1 dot_product_singleton_words analytic_compatibility g r hc
  obtain ⟨f1, coordinate_field_of_hypersurface_1, hf1⟩ := first m1 dot_product_singleton_words number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility g r
  obtain ⟨𝔭, hp1, hp2⟩ := (core_condition_22 g r).2.1
  obtain ⟨fn, exists_factorial_unit_bound, hn⟩ := exists_polynomial_lie_subalgebra_bound (power_series_order_ideal (g + r))
  obtain ⟨group_action_of_lie_data, pi, hi⟩ := exists_polynomial_index_bound 𝔭.toSubmodule
  have P0 := Poly.analytic_at_matrix_of.add (pi.comp exists_factorial_unit_bound)
  have scaled_corrections_mem_valuation_subring := (Poly.const (Fintype.card (power_series_order_ideal g × Fin r))).mul ((local_estimate_polynomial (power_series_order_ideal g × Fin r)).comp (pp.comp P0))
  have BinaryPolynomial_1 := (Poly.const (Fintype.card (Fin r × Fin r))).mul ((local_estimate_polynomial (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Poly.const (Fintype.card (power_series_order_ideal g))
  obtain ⟨e, he⟩ := (((Poly.const 2).mul ((coordinate_field_of_hypersurface_1.comp P0).pow 2)).mul ((((Poly.const 1).add scaled_corrections_mem_valuation_subring).add BinaryPolynomial_1).add
    (n0.mul (n0.mul (((Poly.const 1).add scaled_corrections_mem_valuation_subring).mul scaled_corrections_mem_valuation_subring))))).add pp
  refine ⟨e, fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, exists_alg_equiv_of_fixed_values, hm⟩ := exists_conjugate_finite_index_submodule exists_square_decomposition_of_quartic hS
  have q_ne_gamma := ((dot_product_singleton_words g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := cover_bound_action dot_product_singleton_words hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 b s) 𝔨 𝔥 → RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔥 𝔫 → finite_index_span_condition 𝔫.toSubmodule M →
      lie_subspace_compatible 𝔥 T → quotient_curve_label g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((transpose_bilinear_operation b₀ (exists_derivation_over_algebraic_extension γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := local_matrix_data_trans c1 c2
      rwa [eγ, (((dot_product_singleton_words g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((lie_subspace_compatibility_transfer_1 dot_product_singleton_words linear_independence_eq hs c1 hT.1).1 h2)
      ((symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ : ∃ 𝔥 𝔫, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔥 𝔫 ∧ finite_index_span_condition 𝔫.toSubmodule (N + group_action_of_lie_data (fn N)) ∧ SmallRangeSequence 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (SmallRangeSequence 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : SmallRangeSequence 𝔩 T
    · exact ⟨𝔩, 𝔪, exists_alg_equiv_of_fixed_values, finite_index_span_condition_mono hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, le_one_sub_inv_mul, -⟩ := (core_condition_22 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (normalizer_inter_integral_realization (is_unit_det_of_group_condition q_ne_gamma) exists_alg_equiv_of_fixed_values A) ?_,
      finite_index_span_condition_mono (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((le_one_sub_inv_mul 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_local_matrix_data_1 (is_unit_det_of_group_condition q_ne_gamma) 𝔭
    obtain ⟨h_loc_10035, integer_ring_criterion_of_saturation⟩ := exists_rational_local_matrix_data (is_unit_det_of_group_condition q_ne_gamma) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((linear_independence_eq g r _ q_ne_gamma).2.2.2 _ _ curve_point_vanishing_of_fiber_hypotheses).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((curve_point_vanishing_of_fiber_hypotheses A).1 h)),
      fun h => (hp1 _).2 (((((linear_independence_eq g r _ (linear_independence_eq g r _ q_ne_gamma).1).2.2.2 _ _ (rational_and_local_matrix_data_symm (is_unit_det_of_group_condition q_ne_gamma) integer_ring_criterion_of_saturation)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((integer_ring_criterion_of_saturation A).2 h))⟩
  obtain ⟨z, v, S, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have unit_equation_ratio_height_le : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • rational_box_approximation_of_definable_1 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, eval_sum_smul_basis⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • rational_box_approximation_of_definable_1 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := eval_sum_smul_basis ▸ ((exists_specialization_decomposition m1 (g2.2.1 _ determinant_product_equations_of_fintype)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := exists_rational_local_matrix_data (is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words (one_mem _) v0 hs0)) 𝔥
  have tez_100 : quotient_curve_label g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ determinant_product_equations_of_fintype
    rw [smul_bounded_aeval _ _ _ _ _ m1, inv_mul_cancel₀ unit_equation_ratio_height_le, smul_zero] at this
    rwa [c1, inv_eq_eval_double dot_product_singleton_words v0 hs0, ev, eval_sum_smul_basis, smul_inv_smul₀ two_ne_zero]
  have A1 := (lie_subspace_compatibility_transfer_1 dot_product_singleton_words linear_independence_eq hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := analytic_compatibility g r _ A1.1
  obtain ⟨t1, -, matrix_submodule_bound_combined, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer tez_100)
  obtain ⟨-, u1, mem_subfield_of_algebraic_sequence⟩ := (a2 _ _ _ t1).1.1 (matrix_submodule_bound_combined tez_100 ▸ A1 :)
  obtain ⟨-, coordinate_neighborhood_of_valuation, span_mul_mono⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((core_condition_22 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer tez_100)
  rw [(symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply hT.1 _ hs0.neg).2.1] at u1
  rw [(symmetric_transform_components exists_square_decomposition_of_quartic m1 ad_cube_apply_eq_ad_apply hT.1 _ hs0.neg).2.2] at mem_subfield_of_algebraic_sequence
  obtain ⟨b, evr_100, blm_100⟩ := modular_transition coordinate_neighborhood_of_valuation u1
  obtain ⟨d, exists_valuation_witnesses⟩ : ∃ d, elliptic_quotient_parameter T = rational_matrix_to_real v0 + rational_matrix_to_real (rational_box_approximation_of_definable_1 ℚ b) + d := ⟨elliptic_quotient_parameter T - _, (add_sub_cancel _ _).symm⟩
  have d1 : elliptic_quotient_parameter T + exists_positive_trace_ratio (-v0) - rational_matrix_to_real (rational_box_approximation_of_definable_1 ℚ b) = d := by rw [exists_valuation_witnesses, rational_matrix_map_eq, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((elliptic_quotient_parameter T + exists_positive_trace_ratio (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (blm_100 i j)
  have d3 : (is_semisimple_ad_of_commuting T).map re - (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (v0 + rational_box_approximation_of_definable_1 ℚ b)) d - exists_positive_trace_ratio (s0 + (2 : ℚ)⁻¹ • bilinear_operation_bound v0 (rational_box_approximation_of_definable_1 ℚ b)) ∈ extend_matrix_subspace ℝ (ana_101 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (real_part_smul_mem_extended_subspace mem_subfield_of_algebraic_sequence 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (bilinear_operation_mem_real_extension t1.2.2.2 _ (real_matrix_mem_base_change evr_100) d (d1 ▸ Submodule.sub_mem _ u1 (real_matrix_mem_base_change evr_100)))))
    rw [one_smul, show ∀ y : IteratedIdealBounds r ℝ, (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum y).map re = (is_semisimple_ad_of_commuting T).map re + y from fun _ => rfl, exists_valuation_witnesses]
    simp only [rational_matrix_map_eq, map_add, map_neg, real_matrix_map_smul, bilinear_operation_map, Rat.cast_inv, Rat.cast_ofNat]
    simp only [block_sum_eq_reindex_1, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, bilinear_self_eq_zero]
    module
  obtain ⟨l, shifted_commutator_sandwich_eq_zero, mul_106⟩ := modular_transition span_mul_mono d3
  obtain ⟨v1, height_aeval_le⟩ : ∃ v1, v1 = v0 + rational_box_approximation_of_definable_1 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, finite_list_principle⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • bilinear_operation_bound v0 (rational_box_approximation_of_definable_1 ℚ b) + rational_box_approximation_of_definable_1 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := finite_list_principle ▸ (hs0.add ((transpose_bilinear_operation _ _ m1).smul _)).add (t1.2.1 _ shifted_commutator_sandwich_eq_zero)
  have twm_100 : rel_index_bound_and_finite_cover 1 v1 s1 * quotient_curve_label g r * (rel_index_bound_and_finite_cover 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (denominator_mem_bounded_indices m1 tez_100 evr_100 (Submodule.smul_mem _ (2 : ℚ) shifted_commutator_sandwich_eq_zero))
    rw [affine_matrix_action_formula dot_product_singleton_words (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [inv_eq_eval_double dot_product_singleton_words v1 hs1, height_aeval_le, finite_list_principle]
    convert this using 2 <;> module
  have bracket_quadratic_form_le : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, exists_uniform_adjoint_residual_bound⟩ : ∃ V, int_matrix_cast ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, bracket_quadratic_form_le, height_aeval_le, ev]
    show _ • rational_box_approximation_of_definable_1 ℚ v + _ • rational_box_approximation_of_definable_1 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, int_matrix_cast ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, rational_approximation_pair_bound, bracket_quadratic_form_le, finite_list_principle, eval_sum_smul_basis, ev, block_sum_eq_reindex_1 (_ • _), map_smul,
      LinearMap.smul_apply, ← block_sum_eq_reindex_1]
    show _ • rational_box_approximation_of_definable_1 ℚ S + _ + _ • rational_box_approximation_of_definable_1 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (power_series_order_ideal g × Fin r) * analytic_growth_bound_of_local_estimates (power_series_order_ideal g × Fin r) (sum_range_mul_projector (N + group_action_of_lie_data (fn N))) = FreeGradedGenerators at he d2
  generalize Fintype.card (Fin r × Fin r) * analytic_growth_bound_of_local_estimates (Fin r × Fin r) (sum_range_mul_projector (N + group_action_of_lie_data (fn N))) = M2 at he mul_106
  have x1 : ∀ i j, |exists_positive_trace_ratio v1 i j| ≤ 1 + FreeGradedGenerators := fun i j => by
    have : exists_positive_trace_ratio v1 i j = elliptic_quotient_parameter T i j - d i j := by rw [exists_valuation_witnesses, height_aeval_le, rational_matrix_map_eq, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have deformed_anticommutator : ∀ i j, |exists_positive_trace_ratio s1 i j| ≤ (1 + FreeGradedGenerators + M2 + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * ((1 + FreeGradedGenerators) * FreeGradedGenerators)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (mul_106 i j)
    have h2 := abs_le.1 (matrix_product_entry_bound x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : exists_positive_trace_ratio s1 i j = exists_positive_trace_ratio (s0 + (2 : ℚ)⁻¹ • bilinear_operation_bound v0 (rational_box_approximation_of_definable_1 ℚ b)) i j + l i j := by rw [finite_list_principle]; simp [exists_positive_trace_ratio]
    simp only [← height_aeval_le, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [FreeGradedGenerators.cast_nonneg (α := ℝ)]
  have frame_residual : ∀ Y ≤ 1 + FreeGradedGenerators + M2 + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * ((1 + FreeGradedGenerators) * FreeGradedGenerators)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left map_zeta_ratio_inv_action 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words (one_mem _) v1 hs1)
  obtain ⟨h_arg_6425, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_rational_local_matrix_data hu 𝔩
  have analytic_tensor_entry := (normalizer_inter_integral_realization hu curve_point_vanishing_of_fiber_hypotheses _).2 (lift_compatibility_of_intertwining twm_100)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := par h_arg_6425 𝔩 𝔪 v1 s1 N hs1 curve_point_vanishing_of_fiber_hypotheses exists_alg_equiv_of_fixed_values hm hN analytic_tensor_entry
  have distinguished_value_2 := (Nat.le_add_left _ _).trans he
  have definable_formula_exists_arrays := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 definable_formula_exists_arrays exists_uniform_adjoint_residual_bound is frame_residual
  have auxiliary_polynomial_substitution_1 : (int_matrix_cast ℚ W)ᵀ = int_matrix_cast ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, h_arg_6425, q0, (mul_one q).ge.trans (frame_residual 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun auxiliary_polynomial_substitution_1 i) j),
    fun i j => (entry_le_of_scaled_matrix (Y := 1 + FreeGradedGenerators) exists_uniform_adjoint_residual_bound (by exact_mod_cast x1) i j).trans (by exact_mod_cast frame_residual _ (by omega)),
    fun i j => (entry_le_of_scaled_matrix is deformed_anticommutator i j).trans (by exact_mod_cast frame_residual _ le_rfl), ?_, analytic_tensor_entry, fun h => (curve_point_vanishing_of_fiber_hypotheses _).2 (level_subgroup_of_matrix_and_polynomial h twm_100),
    finite_index_span_condition_mono mixed_anticommutator_eq_scaled_delta distinguished_value_2, finite_index_span_condition_mono y2 distinguished_value_2, finite_index_span_condition_mono h_le_4472 distinguished_value_2⟩
  rw [← inv_smul_smul₀ definable_formula_exists_arrays v1, ← inv_smul_smul₀ definable_formula_exists_arrays s1, ← exists_uniform_adjoint_residual_bound, ← is] at curve_point_vanishing_of_fiber_hypotheses
  exact curve_point_vanishing_of_fiber_hypotheses

end is_admissible_matrix.period_coordinate_list
