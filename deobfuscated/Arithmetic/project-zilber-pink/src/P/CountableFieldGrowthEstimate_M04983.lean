import P.PolarizationSymm_M83762

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.G
open finite_scale_index finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison Matrix Set PolynomialMethods.U.CoordinateComplexityBounds PolynomialMethods.K
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus)
open SiegelGeometry.F (FilteredMatrixExpansion)
variable {D E : IsHypersurfacePresentation} {M R R' d δ : ℕ} {K : IntermediateField ℚ ℂ}

theorem countable_field_growth_estimate (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (lv : F.CanonicalHeights_1) {S : DerivationEmbeddingInvariance} (N : ExplicitInequalities_1 fixed_subfield S) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : analytic_polynomial_principle e) (sd : HeightGrowthBounds D R)
    (matrix_transform_bound_mono_1 : HeightGrowthBounds E R) (l : Ari_100 M R) (c : Countable K.toSubfield) (k : ∀ z, is_dependent_over_set (fixed_subfield R) z → z ∈ K) {x y} (z : bound_succ_of_transfer e x y ∈ E.X)
    (u : is_relative_polynomial_zero_locus D.X ((S.C D).θ M) K δ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {x})) (w : is_relative_polynomial_zero_locus D.X ((S.C D).θ M) K δ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y})) :
    is_relative_polynomial_zero_locus E.X ((S.C E).θ M) K 1 (mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul M) {bound_succ_of_transfer e x y}) := by
  have B := ((S.C E).base M l.1 l.2.1).1
  obtain ⟨α, a1, a2, a3⟩ := exists_theta_orbit_separator (D := D) (fun i => e (.inl i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e s
    obtain ⟨a', b', rfl⟩ := exists_split_fin_vector e t
    rw [ad_pair_apply h, transfer_inl, transfer_inl, transfer_inl]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e s
    exact (transfer_inl a b).symm ▸ ((mem_product_domain_iff h a b).1 m).1) sd.1
  obtain ⟨β, evr_100, blm_100, def_100⟩ := exists_theta_orbit_separator (D := D) (fun i => e (.inr i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e s
    obtain ⟨a', b', rfl⟩ := exists_split_fin_vector e t
    rw [ad_pair_apply h, transfer_inr, transfer_inr, transfer_inr]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e s
    exact (transfer_inr a b).symm ▸ ((mem_product_domain_iff h a b).1 m).2) sd.1
  refine bounded_family_of_filtered_expansion dq c (polynomial_family_of_level_orbit lv B z) fun σ f p m => ?_
  obtain ⟨γ, g, _, rfl, rfl⟩ := id m
  obtain ⟨p, ⟨-, p1, p2⟩, -, -, projection_eq_of_bracket_eq_zero⟩ := exists_common_filtered_expansion (N.transfer_invariant_valuation_predicate E D α 0 M M R matrix_transform_bound_mono_1 sd l l a1 (fun _ => dependent_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2)
    (fun t o => f t (k t o)) (matrix_action_mem_of_maps_le lv g z)
  obtain ⟨q, ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays⟩, -, -, eva_104⟩ := exists_common_filtered_expansion (N.transfer_invariant_valuation_predicate E D β 0 M M R matrix_transform_bound_mono_1 sd l l evr_100 (fun _ => dependent_of_idempotent sd.1 (mul_zero (0 : ℝ))) blm_100)
    (fun t o => f t (k t o)) (matrix_action_mem_of_maps_le lv g z)
  obtain ⟨η, i, rfl⟩ := (B.sep q bracket_quadratic_form_le p p1).1 (div_eq_of_homogeneous_elimination_1 (polarization_symm definable_formula_exists_arrays) p2)
  obtain ⟨γ₁, g1, γ₂, g2, rfl⟩ := (mem_block_group_iff h lv l.2.1 γ).1 g
  obtain ⟨η₁, -, η₂, ite_101, rfl⟩ := (mem_block_group_iff h lv l.2.1 η).1 i
  obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e q
  simp only [a3, def_100, arithmetic_action_block_sum, transfer_inl, transfer_inr] at p1 projection_eq_of_bracket_eq_zero eva_104
  obtain ⟨s, s1, _, rfl, s2⟩ := mem_of_homogeneous_elimination u f ⟨_, g1, _, rfl, rfl⟩ ((mem_product_domain_iff h _ _).1 p1).1 projection_eq_of_bracket_eq_zero
  obtain ⟨t, t1, _, rfl, t2⟩ := mem_of_homogeneous_elimination w f ⟨_, g2, _, rfl, rfl⟩ ((mem_product_domain_iff h _ _).1 bracket_quadratic_form_le).2 eva_104
  exact ⟨_, m, ⟨_, (mem_block_group_iff h lv l.2.1 _).2 ⟨s, s1, η₂ * t, mul_mem ite_101 t1, rfl⟩, _, rfl, by
    rw [arithmetic_action_block_sum, arithmetic_action_block_sum, s2, matrix_mul_action_eq_comp_apply, t2]⟩, p2⟩
theorem projective_image_criterion_mono_1 {n r : ℕ} {L : IntegralLieBracket n} {J} {θ : Fin r → DifferentialGeneratingSystem L J → ℂ} {ζ} (h : ProjectiveImageCriterion L J θ M R ζ) (l : R ≤ R') : ProjectiveImageCriterion L J θ M R' ζ :=
  have k : ∀ {κ : Type} {P : MvPolynomial κ ℤ}, PolynomialExpressionBound R P → PolynomialExpressionBound R' P := fun p => ⟨p.1.trans l, fun m => (p.2 m).trans (Int.ofNat_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.ne, h.sep, h.alg.imp fun _ a => ⟨a.1, k a.2.1, a.2.2⟩,
    h.eqn.imp fun _ a => a.imp fun _ a => ⟨fun P p => k (a.1 P p), a.2⟩⟩
theorem transport_le_integral_lift_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) (h : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 18 R) (s : ℕ) (b : ContainsSpecialLinear_1 (s + 65536)) : (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 99 ≤ exists_integral_lift_of_integer s := by
  have k : ∀ j, (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining j ≤ ack 19 (s + 65536 + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth j).trans_le ((h _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
  refine (k 99).trans ((ack_mono_right 19 ?_).trans_eq (ack_succ_succ 19 (s + 8)).symm)
  refine le_trans ?_ ((ack_le_ack (show 3 ≤ 19 by omega) (add_add_one_le_ack 20 (s + 7))).trans_eq (ack_succ_succ 19 (s + 7)).symm)
  have := Nat.lt_two_pow_self (n := s)
  rw [ack_three, show 20 + (s + 7) + 1 + 3 = s + 31 by omega, pow_add]
  omega

theorem differential_dehomogenization (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (fa : weighted_irreducibility_automorphism_condition) (fr : dehomogenization_coeff_spec_1)
    (ho : analytic_differential_condition_7) (al : alg_of_size_of_invariant_siegel_quot) (fl : power_series_valuation_hypothesis) (ms : finite_index_condition) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) (mv : G.intermediate_field_matrix_condition_2) {F : ℕ → ℕ} (g1 : FixedFieldGeneratorBounds F) (g2 : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 18 R)
    (dyadic_quadratic_valuation_bound : intermediate_field_valuation_extension_condition_2 fixed_subfield) (frame_residual : pol_105 F) (uniform_arithmetic_bounds : is_degree_bound F) (scaled_det_eq_of_mem_span : exists_compatible_level_operators F) : torsion_conjecture := fun n L J M s m cont_diff_at_smul_fderiv_apply M0 lie_word_functional_list entrywise_finite_place_sum => by
  have g := g1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i := fun i => le_self_add.trans ((product_coordinate_model_of_automorphic_norm g b).up (Nat.zero_le i))
  have exists_bounded_lie_data_of_finite_index : ∀ i, projective_point_field_condition L ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) := fun i => ⟨cont_diff_at_smul_fderiv_apply.1.trans (o i), fun a j k => (cont_diff_at_smul_fderiv_apply.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := frame_residual n L _ b (exists_bounded_lie_data_of_finite_index 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨(product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 1, exists_bounded_lie_data_of_finite_index 1, deriv_eq_sub_base_value⟩
  obtain ⟨E, e, h, matrix_transform_bound_mono_1⟩ := exists_doubled_height_presentation sd
  replace sd := height_growth_bounds_mono_1 sd ((product_coordinate_model_of_automorphic_norm g b).up (j := 2))
  replace matrix_transform_bound_mono_1 := height_growth_bounds_mono_1 matrix_transform_bound_mono_1 (o097893 (product_coordinate_model_of_automorphic_norm g b) _ 2)
  have l : Ari_100 M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) := ⟨M0, lie_word_functional_list, entrywise_finite_place_sum.trans (o 2)⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds dyadic_quadratic_valuation_bound
  obtain ⟨a, a1, r, θ, ζ, z, local_congruence_of_intertwining, exists_ring_maps_with_nilpotent_images⟩ := scaled_det_eq_of_mem_span D _ M _ sd (not_countable_image_ball D) l
  obtain ⟨c, k, x1, deformed_anticommutator, cubic_parameter_bound⟩ := uniform_arithmetic_bounds D _ M _ sd (not_countable_image_ball D) l
  obtain ⟨c', k', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := uniform_arithmetic_bounds E _ M _ matrix_transform_bound_mono_1 (not_countable_image_ball E) l
  have valuation_specialization_of_integral_generator := transport_le_integral_lift_bound g g2 s b
  have up : fixed_subfield ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3 := (g1.pair_eq_code_of_equality _).trans ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 2).ge
  refine ⟨r, (mv _ _ J m _ derivation_coordinate_eq_sum M _ r θ ζ _ (projective_image_criterion_mono_1 local_congruence_of_intertwining (((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 2).ge.trans ((product_coordinate_model_of_automorphic_norm g b).up.trans valuation_specialization_of_integral_generator)))
    fun d K f t p v => ?_).imp fun _ w => ⟨ζ, w⟩⟩
  have := scale_dominates_iterate_1 g b
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) a 3 := ⟨a1.trans ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 2).ge⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3)) 4 := ⟨specializes_of_normalized_monomials g b 3 1 le_rfl⟩
  have hierarchy_le_of_domain_vector : A 9 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 30 := specializes_of_normalized_monomials g b 2 28 le_rfl
  have d0 := (countable_of_number_field_bound f).2
  have y : 3 ≤ exists_integral_lift_of_integer s * d := le_trans (by decide) ((((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 99).trans valuation_specialization_of_integral_generator).trans (Nat.le_mul_of_pos_right _ d0))
  have matrix_reduction_of_auxiliary_bounds := fun p (v : Over D.L D.y₀ θ K p) => (exists_ring_maps_with_nilpotent_images K t 1 _).1 (polynomial_bound_of_level_orbit lv fa ho local_congruence_of_intertwining v)
  have mt : ∀ p ∈ D.X, rational_subspace_weight_condition D.L D.y₀ (D.subobject_of_weighted_submodule p) p := fun p u => ⟨⟨(L.small_range_sequence_of_det u).2.1, u, (L.small_range_sequence_of_det u).2.2⟩, fun _ w => sInf_le ⟨w.1, w.2.2⟩⟩
  refine ⟨?_, fun U φ i j w => ?_⟩
  · obtain ⟨γ, i, j⟩ := exists_intermediate_degree_dvd n1 exists_bounded_integer_kernel_generators lv symplectic_comparison_of_auxiliary_bounds zero_free_polydisc_iff_ring_bifiltration fr al ms l sd ((S.C D).base M M0 lie_word_functional_list).1 x1 f
      (IntermediateField.adjoin_simple_le_iff.2 t z) (matrix_reduction_of_auxiliary_bounds p v)
    replace j := bounded_integral_flat_relation.mono j ((add_two_pow_le_pow y ((Nat.pow_le_pow_left (Nat.mul_le_mul_right d ((cubic_parameter_bound _).trans ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator))) k).trans
      (Nat.pow_le_pow_right (by omega) (deformed_anticommutator.trans (o097893 (product_coordinate_model_of_automorphic_norm g b) _ 30)))) hierarchy_le_of_domain_vector).trans
        (Nat.pow_le_pow_right (by omega) ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator)))
    refine ⟨γ, i, {t | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ D.subobject_of_weighted_submodule (arithmeticAction_1 γ p) ∧ ∀ i, |t i| ≤ ((exists_integral_lift_of_integer s * d) ^ exists_integral_lift_of_integer s : ℕ)}, fun t u i => by exact_mod_cast u.2 i,
      (congrArg (rational_subspace_weight_condition D.L D.y₀ · _) (le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ => And.left))
        (bounded_integral_flat_relation.algebraic_independent_of_adjoin_eq_top j fun t u w => Submodule.subset_span ⟨t, ⟨u, w⟩, rfl⟩))).mpr (mt _ (matrix_action_mem_of_maps_le lv i v.1))⟩
  · obtain rfl := i.unique (mt p v.1)
    obtain ⟨K', f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_number_field_containing_dependents fl ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 3) f
    have local_congruence_of_intertwining : ∀ {V}, is_relative_polynomial_zero_locus D.X ((S.C D).θ M) K (a * 1) V → is_relative_polynomial_zero_locus D.X ((S.C D).θ M) K' (a * 1) V := fun u =>
      u.imp fun _ u => ⟨fun P q => ⟨(u.1 P q).1, fun m => f2 ((u.1 P q).2 m)⟩, u.2⟩
    have q := (mem_product_domain_iff h _ _).2 ⟨v.1, w.1⟩
    obtain ⟨γ, i, u⟩ := exists_intermediate_degree_dvd n1 exists_bounded_integer_kernel_generators lv symplectic_comparison_of_auxiliary_bounds zero_free_polydisc_iff_ring_bifiltration fr al ms l matrix_transform_bound_mono_1 ((S.C E).base M M0 lie_word_functional_list).1 mixed_anticommutator_eq_scaled_delta f1 (map_ring_bifiltration_exp_mul_exp _ (dependent_mono_1 (N.nm E M _ matrix_transform_bound_mono_1 l).ζ up))
      (countable_field_growth_estimate dq lv N h sd matrix_transform_bound_mono_1 l (countable_of_number_field_bound f1).1 (fun t o => map_ring_bifiltration_exp_mul_exp t (dependent_mono_1 o up)) q (local_congruence_of_intertwining (matrix_reduction_of_auxiliary_bounds p v)) (local_congruence_of_intertwining (matrix_reduction_of_auxiliary_bounds _ w)))
    obtain ⟨α, -, β, -, rfl⟩ := (mem_block_group_iff h lv lie_word_functional_list γ).1 i
    refine (den lv lie_compatible_arithmetic_action invariant_eq_prod_one_sub_sq h matrix_transform_bound_mono_1 j q i u).imp fun T t => ⟨t.1, t.2.1.trans ((add_two_pow_le_pow y (add_two_pow_le_pow y ((Nat.pow_le_pow_left ?_ k').trans
      (Nat.pow_le_pow_right (by omega) (y2.trans (o097893 (product_coordinate_model_of_automorphic_norm g b) _ 30)))) hierarchy_le_of_domain_vector) hierarchy_le_of_domain_vector).trans
        (Nat.pow_le_pow_right (by omega) ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator))), t.2.2⟩
    rw [mul_comm d, ← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ (h_le_4472 1)).trans ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 99).trans valuation_specialization_of_integral_generator))
theorem top (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (fa : weighted_irreducibility_automorphism_condition) (fr : dehomogenization_coeff_spec_1)
    (ho : analytic_differential_condition_7) (al : alg_of_size_of_invariant_siegel_quot) (fl : power_series_valuation_hypothesis) : polynomial_filtration_condition_2 := fun submodule_bound_of_analytic_estimates exists_homogeneous_of_bounded_polynomial ms invariant_eq_prod_one_sub_sq mv _ ok =>
  differential_dehomogenization n1 exists_bounded_integer_kernel_generators dq lv lie_compatible_arithmetic_action symplectic_comparison_of_auxiliary_bounds zero_free_polydisc_iff_ring_bifiltration fa fr ho al fl ms invariant_eq_prod_one_sub_sq mv ok.transfer_invariant_valuation_predicate.1 ok.transfer_invariant_valuation_predicate.2 ok.dyadic_quadratic_valuation_bound ok.frame_residual (uniform_arithmetic_bounds submodule_bound_of_analytic_estimates exists_homogeneous_of_bounded_polynomial ok)

end PolynomialMethods.G
