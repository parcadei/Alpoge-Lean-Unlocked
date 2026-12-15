import P.ExistsIntegralAdjointSeparator_M13985

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem matrix_differential_condition_transfer {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.Closed_1 X 𝓕 = F.Closed_1 X 𝓕') (is_subalgebra_orbit_image : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ (F.zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image → F.zilber_pink_height_bound_2 X 𝓕' is_subalgebra_orbit_image) ∧ (F.witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image → F.witt_lift_matrix_differential_condition X 𝓕' is_subalgebra_orbit_image) := by
  have a : F.matrix_domain_condition X 𝓕 = F.matrix_domain_condition X 𝓕' := by unfold F.matrix_domain_condition; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.exists_convex_interpolation_data; rw [a]
  refine ⟨b, ?_, ?_⟩
  · unfold F.zilber_pink_height_bound_2; rw [a]; exact id
  · unfold F.witt_lift_matrix_differential_condition F.domain_pair_condition F.local_derivation_defect; rw [a, b]; exact id

theorem action_preimage_card_bound (H : WeightedAutomorphyFactor) (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {γ : GermExpressionBound (g + r)} (p : laurent_series_compatible γ) {W} (h : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W) :
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) {T ∈ theta_coordinate_value_pow_four_transform g r | arithmeticAction_1 γ.1 T ∈ W} := by
  obtain ⟨e, e0, local_congruence_of_intertwining⟩ := combine_algebra_blocks.mono
  obtain ⟨π, ζ, -, -, k⟩ := local_congruence_of_intertwining γ p
  refine closed_preimage_of_valuation_comparison (fun T t => H.aeval_mem_valuation_subring_2 p t) (fun x => ζ (x.1, (π x.1).symm x.2)) (fun x => (x.1, (π x.1).symm x.2))
    (fun T t => ?_) h
  obtain ⟨s, s1, s2⟩ := k T t
  refine ⟨s, fun z => pow_ne_zero e (H.interpolation_bound_of_height p t) (by rw [← s1, z, zero_pow (by omega)]), funext fun x => ?_⟩
  simpa [mul_assoc] using s2 (x.1, (π x.1).symm x.2)

theorem closed_transform_of_automorphy (H : WeightedAutomorphyFactor) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) (hM : 0 < M) {N : ℕ} (exists_monic_division_degree_bound : N ∣ M) {γ : GermExpressionBound (g + r)} (p : laurent_series_compatible γ)
    {W} (h : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W) :
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family fun T => co M (scaled_from_cols_weight_le (N : ℚ)⁻¹ T)) {T ∈ theta_coordinate_value_pow_four_transform g r | scaled_from_cols_weight_le (N : ℚ)⁻¹ (arithmeticAction_1 γ.1 T) ∈ W} := by
  obtain ⟨γ₀, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant p
  obtain ⟨δ, e⟩ := H.exists_extension_of_transcendence_basis γ₀ (0 : is_projective_tensor_power g r ℤ) (c := 0) isSymm_zero fun i j => ⟨0, by simp [nat_matrix_cast]⟩
  obtain ⟨L, rfl⟩ := exists_monic_division_degree_bound
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hM).ne'
  have analytic_at_of_local_condition : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hM).ne'
  have exists_uniform_adjoint_residual_bound : ∀ (o : analytic_index_space r) j, ∃ n : ℤ, exi_110 o j = n := fun o j => by
    rcases o with _ | o
    · exact ⟨0, rfl⟩
    · simp only [exi_110, Option.elim]; split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  choose m hm using exists_uniform_adjoint_residual_bound
  have weighted_idempotent_presentation : ∀ o, (exists_positive_trace_ratio ((N : ℚ)⁻¹ • nat_matrix_cast b) *ᵥ fun j => (exi_110 o j : ℝ)) =
      fun i => ((L * (b *ᵥ m o) i : ℤ) : ℝ) / (N * L : ℕ) := fun o => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hm, exists_positive_trace_ratio, nat_matrix_cast, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  choose π ζ hπ using fun x : is_admissible_complex_matrix g r (N * L) => theta_transform_up_to_scalar hM (fun i => L * (b *ᵥ m x.1) i) x.2
  have auxiliary_polynomial_substitution_1 := fun v => symmetric_transform (H.directional_difference_is_symmetric 1 ((N : ℚ)⁻¹ • nat_matrix_cast b) (d.auxiliary_polynomial_substitution_1.smul ((N : ℚ)⁻¹ * (N : ℚ)⁻¹)) v)
  have t1 : toR (1 : upper_half_plane_relation g ℚ) = 1 := by simp [toR]
  have c1 := closed_preimage_of_valuation_comparison (a := fun T => field_range_le_of_ratios_generate (local_component_lifting T) (elliptic_quotient_parameter T + exists_positive_trace_ratio ((N : ℚ)⁻¹ • nat_matrix_cast b))
    (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (valuation_of_directional_difference 1 ((N : ℚ)⁻¹ • nat_matrix_cast b) (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ) (elliptic_quotient_parameter T))))
    (fun T t => H.pow_mul_mem_of_span_mul_le t.2 _ (((H.ad_cube_apply_eq_ad_apply g r).1 T t).2.1.add (auxiliary_polynomial_substitution_1 _)))
    (fun x => ζ x * exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter x.1) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) (fun x => (x.1, π x)) (fun T t => by
      obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
      rw [H.local_component_lifting_recover hτ v hs, H.quotient_parameter_reconstruction hτ v hs, H.recover_semisimple_parameter hτ v hs]
      have u := hs.add (auxiliary_polynomial_substitution_1 v)
      refine ⟨1, one_ne_zero, funext fun x => ?_⟩
      rw [one_smul, coefficient_eq_mul_exp evr_100 (H.pow_mul_mem_of_span_mul_le hτ _ u), coefficient_eq_mul_exp evr_100 t, H.local_component_lifting_recover hτ v hs, H.quotient_parameter_reconstruction hτ v hs, H.recover_semisimple_parameter hτ v hs,
        H.local_component_lifting_recover hτ _ u, H.quotient_parameter_reconstruction hτ _ u, H.recover_semisimple_parameter hτ _ u, valuation_of_directional_difference, t1, Matrix.one_mul, exists_nonzero_twisted_power_sum, Matrix.map_add _ ofReal_add,
        lift_character_mul, lift_character_mul, ← exists_nonzero_twisted_power_sum, ← exists_nonzero_twisted_power_sum, quadratic_phase_formula, Matrix.add_mulVec, weighted_idempotent_presentation]
      linear_combination (exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter x.1) s * exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter x.1) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) * hπ x τ _) h
  convert exists_prime_le_of_derivative_det_not_mem (σ := scaled_from_cols_weight_le (N : ℚ)⁻¹) (fun T t => (H.scalar_pullback_properties _ t).1) (action_preimage_card_bound H combine_algebra_blocks e.admissible_on_group c1) using 1
  refine Set.ext fun T => and_congr_right fun t => ?_
  have a1 := (H.scalar_pullback_properties (N : ℚ)⁻¹ t).1
  simp only [Set.mem_ofPred_eq, a1, H.aeval_mem_valuation_subring_2 e.admissible_on_group a1, true_and]
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  have z : ∀ v : is_projective_tensor_power g r ℝ, exists_nonzero_twisted_power_sum (valuation_of_directional_difference (exists_derivation_over_algebraic_extension γ₀.1) (nat_matrix_cast 0) 0 v) = 0 ∧ exists_positive_trace_ratio (nat_matrix_cast (0 : is_projective_tensor_power g r ℤ)) = 0 := fun v => by
    simp [valuation_of_directional_difference, bilinear_operation_bound, exists_positive_trace_ratio, nat_matrix_cast, exists_nonzero_twisted_power_sum]
  have a2 := scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ
  rw [H.field_range_transform _ d hτ v hs, field_range_rational_scaling, H.exists_lift_of_arithmetic_action hτ _ (hs.smul _) e, (z _).1, (z v).2, add_zero, add_zero,
    H.local_component_lifting_recover a2 _ (hs.smul _), H.quotient_parameter_reconstruction a2 _ (hs.smul _), H.recover_semisimple_parameter a2 _ (hs.smul _), valuation_of_directional_difference, valuation_of_directional_difference, t1, Matrix.one_mul]

theorem coordinate_image_under_embedding (H : WeightedAutomorphyFactor) (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {σ : WittCoordinateLift (g + r) → WittCoordinateLift (g + r)} {D} (m : ∀ T ∈ D, σ T ∈ theta_coordinate_value_pow_four_transform g r) :
    up (theta_coordinate_value_pow_four_transform g r) (co M) σ D = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (σ '' D) := by
  ext T; constructor
  · rintro ⟨t, p, hp, e⟩
    obtain ⟨γ, a, b⟩ := combine_algebra_blocks.sep _ (m p hp) T t e
    exact ⟨γ, a, _, ⟨p, hp, rfl⟩, b⟩
  · rintro ⟨γ, a, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨H.aeval_mem_valuation_subring_2 ((combine_algebra_blocks.mem γ).1 a).1 (m p hp), p, hp, ((combine_algebra_blocks.mem γ).1 a).2 _ (m p hp)⟩
theorem analytic_sequence_scaled_block (H : WeightedAutomorphyFactor) (core_condition_22 : analytic_continuity_condition_1) (pu : annihilator_analytic_continuation) (t : ℚ) {𝔥 : Lie (g + r)} {T} (a : SmallRangeSequence 𝔥 T) :
    ∃ h_arg_9587, SmallRangeSequence h_arg_9587 (scaled_from_cols_weight_le t T) ∧ scaled_from_cols_weight_le t '' analytic_sequence_of_auxiliary_hypotheses 𝔥 T = analytic_sequence_of_auxiliary_hypotheses h_arg_9587 (scaled_from_cols_weight_le t T) := by
  obtain ⟨x, y, -, -, z⟩ := (pu g r r (t • 1)).1 T a.1
  obtain ⟨-, le, ad, -⟩ := (core_condition_22 g r).2.2 T a.1
  obtain ⟨n, e, -⟩ := z 𝔥 (ad 𝔥 a).1
  rw [(H.scalar_pullback_properties t a.1).2.2.2.1, Set.image_congr fun T' (h : T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T) => (H.scalar_pullback_properties t h.1).2.2.2.1]
  refine ⟨_, ⟨x, n.2.1, Submodule.span_mono (Set.image_mono ?_) ((core_condition_22 g r).2.2 _ x).1.2.2⟩, e⟩
  rw [y]
  exact LieSubalgebra.lieSpan_mono fun A ⟨c, a', v, S, h, k⟩ => ⟨c, a', v, S, le 𝔥 a.2.2 h, k⟩
theorem arithmetic_image_analytic_locus (H : WeightedAutomorphyFactor) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (linear_independence_eq : analytic_continuity_condition_11) {γ : GermExpressionBound (g + r)} (p : laurent_series_compatible γ) {𝔥 : Lie (g + r)} {T} (a : SmallRangeSequence 𝔥 T) :
    ∃ h_arg_9587, SmallRangeSequence h_arg_9587 (arithmeticAction_1 γ.1 T) ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔥 T = analytic_sequence_of_auxiliary_hypotheses h_arg_9587 (arithmeticAction_1 γ.1 T) := by
  obtain ⟨h_arg_9587, j⟩ := (lie_compatible_arithmetic_action _ _ (H.differential_estimate_of_coefficient_bounds γ)).1 𝔥
  obtain ⟨-, x, y, -⟩ := ((linear_independence_eq g r _ ((H.dot_product_singleton_words g r).2.2.1 γ p).1).2.2.2 𝔥 h_arg_9587 j).2.2 T a.1
  rw [show arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) from funext (arithmetic_action_block_formula _)]
  exact ⟨h_arg_9587, x a, y⟩

theorem siegel_polynomial_transfer (pair_eq_code_of_equality : SiegelCoordinateHypotheses) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (pu : annihilator_analytic_continuation) (tr : analytic_derivative_condition_23)
    (evr_100 : vector_submodule_of_matrix) (go : analytic_number_field_condition_1) (hb : admissible_weight) (local_congruence_of_intertwining : is_admissible_matrix.uniform_valuative_condition) (mu' : matrix_submodule_hypothesis) (period_lattice_transform : valuation_family_scalar_condition) (al : integral_matrix_spec_and_dimension_formula) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) : zilber_pink_height_of_box_parametrization := by
  intro z g r Γ hΓ
  have H : WeightedAutomorphyFactor := ⟨pair_eq_code_of_equality.matrix_nondegenerate, pair_eq_code_of_equality.binary_map_property_1, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := hΓ.2
  obtain ⟨M₀, p₀, h⟩ := (((go g).eve_100 (mu' g)).eve_100 (al g)).eve_100 (z g)
  have hM := Nat.mul_pos p₀ is_compatible_lie_extension
  have exists_monic_division_degree_bound : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ hM (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  have s0 : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  obtain ⟨D⟩ := mu' r ⊥ s0
  have combine_algebra_blocks := hb g r M c 𝒯 G
  obtain ⟨⟨h_arg_14064, md'⟩, -⟩ := local_congruence_of_intertwining g r M c 𝒯 G
  obtain ⟨sp, mollify_support_and_fderiv⟩ := al r ⊥ D
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have ist_101 := scale_inverse_cancel (g := g) (r := r) (inv_mul_cancel₀ n)
  have ite_101 := scale_inverse_cancel (g := g) (r := r) (mul_inv_cancel₀ n)
  have cont_diff_at_smul_fderiv_apply := fun t T (h : T ∈ theta_coordinate_value_pow_four_transform g r) => (H.scalar_pullback_properties t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), bounded_doubled_coordinates g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  obtain ⟨e1, e2, h_loc_11365⟩ := matrix_differential_condition_transfer (X := theta_coordinate_value_pow_four_transform g r) (𝓕 := D.exists_valuation_comparison_family) (𝓕' := F.exists_valuation_comparison_family (co M)) (funext fun W => propext (by
    have := ((period_lattice_transform g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((core_condition_22 g r).2.2 T (combine_coordinate_families cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [extend_matrix_subspace] using h
    simpa [idempotent_glue_mul] using t)) D.is_subalgebra_orbit_image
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
  refine fin pair_eq_code_of_equality.symplectic_shift pair_eq_code_of_equality.integral_extension_condition_13 pair_eq_code_of_equality.level_subgroup_1 pair_eq_code_of_equality.group_condition_1 tr (a := fun γ : GermExpressionBound (g + r) => arithmeticAction_1 γ.1) (Γ := Γ) (σ := scaled_from_cols_weight_le (N : ℚ)⁻¹)
    (pair_eq_code_of_equality.siegel_finiteness _ _ _ _ _ md').1 (e2 (pair_eq_code_of_equality.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ D.model sp).1) (h_loc_11365 fun V h => z r ⊥ D V h trivial) md'.ne
    (cont_diff_at_smul_fderiv_apply _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩) ?_
    (fun T t => ⟨scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic T, fun γ a => ⟨H.aeval_mem_valuation_subring_2 (hΓ.1 γ a) t, fun δ b => H.siegel_arithmetic_action_mul (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => closed_transform_of_automorphy H evr_100 combine_algebra_blocks hM exists_monic_division_degree_bound (hΓ.1 γ a) h)
    (group_action_of_lie_data.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ Y = analytic_sequence_of_auxiliary_hypotheses 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'
  · have := mollify_support_and_fderiv 𝔭 _ p1 (u0 _)
    rw [finrank_bot, add_zero, p2, projection_eq_of_bracket_eq_zero, e1] at this
    rw [coordinate_image_under_embedding H combine_algebra_blocks (cont_diff_at_smul_fderiv_apply _), ← this]
    congr 2
    exact Set.Subset.antisymm (by rintro _ ⟨T, t, rfl⟩; exact cont_diff_at_smul_fderiv_apply _ T t) fun T t => ⟨_, cont_diff_at_smul_fderiv_apply N T t, ist_101 T⟩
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
