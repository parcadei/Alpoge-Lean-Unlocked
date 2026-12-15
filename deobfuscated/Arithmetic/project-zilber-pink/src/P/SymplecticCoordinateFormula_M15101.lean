import P.AevalPderivPolynomialAeval_M08742
import P.ExistsRingHomExtensionOfIntegral_M88843
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.G
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 (period_point_functional L rel_101 intertwining_condition integral_block_form block_matrix_data assemble_complex_blocks matrix_index_list_1 lie_word_functional_list prime_dvd_of_deriv_eq_zero_of_residue_eq_zero siegel_lattice_integrality com_124 prime_ideal_matrix_lift adjoint_orbit_functions conjugate_period_lattice_iff_local matrix_congruent_iff_map_eq approximate_translations_of_small_range galois_level_compatibility_iff WeightedIrreducibilityBounds has_normalized_inverse_data index_matrix analytic_index_matrix symplectic_form_chart)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)} {u : ℕ → upper_half_plane_relation (g + r) ℤ}
variable {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L₀ 𝔲 : Sub r}

theorem symplectic_coordinate_formula (c : ℚ) (a : upper_half_plane_relation g ℚ) (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) :
    mul_vec_eq_zero_of_det_ne_zero (intermediate_field_of_polynomial_hypotheses (bounded_aeval_of_common_denominator c a v S)) = number_field_prime_condition_16.indexed_polynomial_row (J (Fin g) ℤ) c (intermediate_field_of_polynomial_hypotheses a) (intermediate_field_of_polynomial_hypotheses v) (intermediate_field_of_polynomial_hypotheses S) := by
  have : mul_vec_eq_zero_of_det_ne_zero (bounded_aeval_of_common_denominator c a v S) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) := by rw [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, reindex_roundtrip]
  refine (congrArg intermediate_field_of_polynomial_hypotheses this).trans ?_
  rw [number_field_prime_condition_16.indexed_polynomial_row, ← complexify_symplectic_matrix]
  ext (i | i | i) (j | j | j) <;> simp [intermediate_field_of_polynomial_hypotheses, mul_apply, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
theorem normalized_inverse_of_injective {X : ℕ → upper_half_plane_relation (g + r) ℂ} (h : has_normalized_inverse_data fun K => mul_vec_eq_zero_of_det_ne_zero (X K)) : has_normalized_inverse_data X := by
  have := h.cont_diff_at_smul_fderiv_apply (fun i _ => (spe_100 g r).symm i) fun _ j => (spe_100 g r).symm j
  simp only [mul_vec_eq_zero_of_det_ne_zero, submatrix_apply, Equiv.apply_symm_apply] at this; exact this
theorem normalized_inverse_over_field (c : ℚ) {a : ℕ → upper_half_plane_relation g ℚ} {v : ℕ → is_projective_tensor_power g r ℚ} {S : ℕ → IteratedIdealBounds r ℚ} (h1 : has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (a K))
    (h2 : has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (v K)) (h3 : has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (S K)) : has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (bounded_aeval_of_common_denominator c (a K) (v K) (S K)) := by
  have := (number_field_prime_condition_16.normalized_inverse_block_matrix h1 h2 (h2.T.mul (number_field_prime_condition_16.normalized_inverse_complexify fun _ => J (Fin g) ℤ)).exi_106 h3).add
    (constant_matrix_has_normalized_inverse (fromBlocks 0 0 0 (fromBlocks ((-c - 1) • 1) 0 0 ((c - 1) • 1))))
  refine normalized_inverse_of_injective ((congrArg has_normalized_inverse_data (funext fun K => ?_)).mpr this)
  rw [symplectic_coordinate_formula, number_field_prime_condition_16.indexed_polynomial_row]
  generalize -((intermediate_field_of_polynomial_hypotheses (v K))ᵀ * com_124 (J (Fin g) ℤ)) = q
  ext (i | i | i) (j | j | j) <;> simp [block_matrix_data, intermediate_field_of_polynomial_hypotheses, one_apply, apply_ite (Rat.cast : ℚ → ℂ)] <;> split_ifs <;> simp
theorem intertwining_error_sub {R : Type} [Ring R] {P E A G E' d : R} (h : G * E' = A * G) :
    P * E - A * P = (P - G * d) * E - A * (P - G * d) + G * (d * E - E' * d) := by
  rw [mul_sub G, ← mul_assoc G E', h]; noncomm_ring
theorem mat_110 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (continuous_polynomial_of_lie_reduction : finite_place_chordal_distance_properties.coordinate_algebra_intermediate_integrality) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (hF : analytic_continuation_hypothesis_1)
    (evr_100 : vector_submodule_of_matrix) (m : ConjugateLiftConditions σ T T' u) (s : HomogeneousMonomialCircuit 𝔲 T B L₀) : ∃ β B', map_matrix_projector_formulas β ∧ local_component_lifting (upper_half_plane_action β T') = local_component_lifting T' ∧ HomogeneousMonomialCircuit 𝔲 (upper_half_plane_action β T') B' L₀ ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ has_prescribed_valuation_exponents (fun K => intermediate_field_of_polynomial_hypotheses β * com_124 (u K)) (exists_quartic_duplication_matrix (mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) B L₀))
        (exists_quartic_duplication_matrix (mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T')) B' L₀)) := by
  obtain ⟨b₀, c₀, B', 𝒯, b, c, d, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274, h12⟩ := number_field_prime_condition_16.mat_110 (approximate_translations_of_small_range l1 m.pure.src)
    (approximate_translations_of_small_range l1 m.pure.tgt) (projective_interpolant hF m.pure.src) (projective_interpolant hF m.pure.tgt) (homogeneous_relation_matrix evr_100 m) ((ad_cube_apply_eq_ad_apply g r).1 _ m.src).2.1
    ((ad_cube_apply_eq_ad_apply g r).1 _ m.tgt).2.1 (by rw [number_field_prime_condition_16.map_symplectic_matrix_real]; exact ((l1 g).1 _ m.pure.src).2.2.1) number_field_prime_condition_16.map_symplectic_form_rat_1.symm s.1.2.1 s.1.2.2.2
    (fun x hx => by
      have := ((exists_affine_fourth_power_repr g).2.2.2.2 _ m.pure.src).1.2.2
      generalize complex_of_rooted_direction_system (local_component_lifting T) = Y at this
      induction this using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact Submodule.subset_span ⟨_, s.1.2.2.1 y hy x hx, number_field_prime_condition_16.map_mod_principal_mul _ _⟩
      | zero => rw [Matrix.zero_mul]; exact zero_mem _
      | add x y _ _ p q => rw [Matrix.add_mul]; exact add_mem p q
      | smul t x _ p => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ p) s.2.2.1 s.2.2.2
  obtain ⟨-, a2, a3, le_one_sub_inv_mul⟩ := symmetric_period_translation exists_square_decomposition_of_quartic ad_cube_apply_eq_ad_apply m.tgt (one_mem _) b₀ h1
  rw [((exists_square_decomposition_of_quartic g).2.2.1 _).1] at a2
  rw [transform_single_one, Matrix.one_mul] at a3 le_one_sub_inv_mul
  have t' : IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T')) B' L₀ := ⟨((exists_affine_fourth_power_repr g).2.2.2.2 _ m.pure.tgt).1.2.1, s.1.2.1,
    fun a ha => h4 a (weighted_subobject_commutes exists_affine_fourth_power_repr m.pure.tgt h3 a ha), h5⟩
  refine ⟨_, B', projector_formulas_of_symmetric dot_product_singleton_words b₀ h1, a2, ⟨a2.symm ▸ t', s.2.1, ?_, le_one_sub_inv_mul.symm ▸ h7⟩, h2, fun A hA => ?_⟩
  · rw [matrix_eq_of_twisted_sums (a3.trans (show _ = exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T' + exists_positive_trace_ratio b₀) by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, intermediate_field_of_polynomial_hypotheses]))]; exact abv_100
  obtain ⟨t, a, ha, x, hx, S, hS, rfl⟩ := (exists_block_factorization m1 s.1).1 hA
  obtain ⟨a', p1, p2, projection_eq_of_bracket_eq_zero⟩ := siegel_reduction_of_lie_normalizer exists_affine_fourth_power_repr lie_normalizer_reduction_1 continuous_polynomial_of_lie_reduction exists_alg_equiv_of_fixed_values m.pure a ha
  obtain ⟨x', k, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h12 x hx
  have c1 := fun K => bilinear_translation_identity dot_product_singleton_words (b K) (c K) t (t'.1 _ (linear_map_bracket_condition (p1 K))) (x' K) ((k K : ℚ) • S)
  have c2 : ∀ K, rel_index_bound_and_finite_cover 1 (b K) (c K) * rel_index_bound_and_finite_cover 1 (-b K) (-c K) = 1 := fun K => by
    rw [(((dot_product_singleton_words g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((dot_product_singleton_words g r).1 ℚ).2.1]; simp [bilinear_operation_bound]
  have n1 : ∀ {a b : Type} (X : Matrix a b ℚ), intermediate_field_of_polynomial_hypotheses (-X) = -intermediate_field_of_polynomial_hypotheses X := fun X => by ext; simp [intermediate_field_of_polynomial_hypotheses]
  have definable_vector_combination : ∀ {b : ℕ → is_projective_tensor_power g r ℚ} {c : ℕ → IteratedIdealBounds r ℚ}, (has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (b K)) → (has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (c K)) →
      has_normalized_inverse_data fun K => intermediate_field_of_polynomial_hypotheses (rel_index_bound_and_finite_cover 1 (b K) (c K)) := fun p q => normalized_inverse_of_injective (by simp only [matrix_extension_block_formula]; exact number_field_prime_condition_16.normalized_inverse_of_complex_blocks (constant_matrix_has_normalized_inverse 1) p q)
  have extend_rational_matrix_algebra := ((definable_vector_combination h_loc_102 hlo_156).mul (normalized_inverse_over_field t p2 definable_formula_exists_arrays (S := fun K => (k K : ℚ) • S)
    (by simp only [complexify_matrix_rat_smul, Rat.cast_intCast]; exact (constant_matrix_has_normalized_inverse S).point_condition_zsmul k))).mul
      (definable_vector_combination (b := fun K => -b K) (c := fun K => -c K) (by simp only [n1]; exact h_loc_102.exi_106) (by simp only [n1]; exact hlo_156.exi_106))
  simp only [← matrix_lift_mul_2, c1] at extend_rational_matrix_algebra
  simp only [mul_assoc, c2, mul_one] at extend_rational_matrix_algebra
  have norm_bound_operator_action := fun K => t'.2.2.1 _ (linear_map_bracket_condition (p1 K)) _ (h_loc_9582 K).1
  refine ⟨_, fun K => (exists_block_factorization m1 t').2 ⟨t, _, p1 K, _, add_mem (sub_mem (bracket_quadratic_form_le K) (norm_bound_operator_action K)) (B'.smul_mem t (h_loc_9582 K).1), _,
    add_mem (sub_mem (add_mem (L₀.smul_mem _ hS) (t'.2.2.2 _ (h_loc_9582 K).1 _ (bracket_quadratic_form_le K)))
      (L₀.smul_mem _ (t'.2.2.2 _ (h_loc_9582 K).1 _ (norm_bound_operator_action K))))
      (L₀.smul_mem _ (h_loc_9582 K).2), rfl⟩, extend_rational_matrix_algebra, ?_⟩
  have decode_assignment : WeightedIrreducibilityBounds fun K => intermediate_field_of_polynomial_hypotheses (rel_index_bound_and_finite_cover 1 b₀ c₀) * com_124 (u K) - intermediate_field_of_polynomial_hypotheses (rel_index_bound_and_finite_cover 1 (b K) (c K)) * reindex (spe_100 g r) (spe_100 g r) (com_124 (d K)) :=
    weighted_irreducibility_of_det (h_loc_5274.congr fun K _ => (matrix_transform_mul _ _ _ _).trans (by
      rw [matrix_extension_block_formula, matrix_extension_block_formula, reindex_roundtrip, transform_single_one]; rfl))
  have E2 : WeightedIrreducibilityBounds fun K => reindex (spe_100 g r) (spe_100 g r) (com_124 (d K)) * intermediate_field_of_polynomial_hypotheses (bounded_aeval_of_common_denominator t a x S) -
      intermediate_field_of_polynomial_hypotheses (bounded_aeval_of_common_denominator t (a' K) (x' K) ((k K : ℚ) • S)) * reindex (spe_100 g r) (spe_100 g r) (com_124 (d K)) :=
    weighted_irreducibility_of_det ((eva_104 t (intermediate_field_of_polynomial_hypotheses a) (fun K => intermediate_field_of_polynomial_hypotheses (a' K)) (intermediate_field_of_polynomial_hypotheses S) (by simp only [← projection_eq_of_decomposition]; exact projection_eq_of_bracket_eq_zero)).congr fun K _ =>
      (matrix_transform_mul _ _ _ _).trans (by rw [symplectic_coordinate_formula, symplectic_coordinate_formula, reindex_roundtrip, complexify_matrix_rat_smul, Rat.cast_intCast]; rfl))
  refine (((decode_assignment.mul (constant_matrix_has_normalized_inverse (bounded_aeval_of_common_denominator t a x S))).fg_adjoin_and_is_transcendence_basis (extend_rational_matrix_algebra.mul_mem_ideal_smul_subalgebra decode_assignment)).add ((definable_vector_combination h_loc_102 hlo_156).mul_mem_ideal_smul_subalgebra E2)).congr fun K _ => ?_
  have := congrArg intermediate_field_of_polynomial_hypotheses (c1 K)
  rw [matrix_lift_mul_2, matrix_lift_mul_2] at this
  exact intertwining_error_sub this
theorem matrix_continuation (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (g1 : unlikely_intersection_height_bound_2) (continuous_polynomial_of_lie_reduction : finite_place_chordal_distance_properties.coordinate_algebra_intermediate_integrality) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (m1 : block_coordinate_linearity_and_recovery)
    (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (hF : analytic_continuation_hypothesis_1) (evr_100 : vector_submodule_of_matrix) (ga : matrix_submodule_condition_5) (g2 : polynomial_atlas_evaluation_condition)
    (lift_compatibility_of_intertwining : analytic_polynomial_condition_54) : invariant_valuation_matrix_submodule_condition := by
  intro g r
  have main : ∀ σ (T T' : WittCoordinateLift (g + r)) u (𝔲 : Sub r), ConjugateLiftConditions σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
      dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T') T' ≤ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T ∧ (dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T ≤ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T') T' →
        has_prescribed_valuation_exponents (fun K => com_124 (u K)) (exists_quartic_duplication_matrix (witt_lie_lift 𝔲 T)) (exists_quartic_duplication_matrix (witt_lie_lift 𝔲 T'))) := fun σ T T' u 𝔲 m hu => by
    have mv : ∀ {α X}, map_matrix_projector_formulas α → X ∈ theta_coordinate_value_pow_four_transform g r → upper_half_plane_action α X ∈ theta_coordinate_value_pow_four_transform g r ∧ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 (upper_half_plane_action α X)) (upper_half_plane_action α X) = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 X) X ∧
        (∀ A ∈ exists_quartic_duplication_matrix (witt_lie_lift 𝔲 X), α * A * α⁻¹ ∈ exists_quartic_duplication_matrix (witt_lie_lift 𝔲 (upper_half_plane_action α X))) ∧
        ∀ A ∈ exists_quartic_duplication_matrix (witt_lie_lift 𝔲 (upper_half_plane_action α X)), α⁻¹ * A * α ∈ exists_quartic_duplication_matrix (witt_lie_lift 𝔲 X) := fun {α X} p q => by
      obtain ⟨c0, -, c1, c2⟩ := linear_independence_eq g r α p
      have a := ((number_field_polynomial_data_2 g r X q).2.2.2 α p).1
      have i := nonsing_inv_nonsing_inv α (SymplecticGroup.symplectic_det p.1)
      refine ⟨a, ((c2 _ _ (c1 𝔲 X q)).2.2 X q).2.2.2, fun A h => (c2 _ _ (c1 𝔲 X q)).2.1 A h
        (((core_condition_22 g r).2.2 X q).2.2.2.2.2 𝔲 hu).1.2.1, fun A h => ?_⟩
      have := ((linear_independence_eq g r _ c0).2.2.2 _ (witt_lie_lift 𝔲 X) fun Y => by
        rw [c1 𝔲 X q, i, ← mul_assoc, ← mul_assoc, (projector_formulas_inv p).2, one_mul, mul_assoc, (projector_formulas_inv p).2, mul_one]).2.1 A h
        (((core_condition_22 g r).2.2 _ a).2.2.2.2.2 𝔲 hu).1.2.1
      rwa [i] at this
    obtain ⟨b, c, hc, w⟩ := (analytic_compatibility g r T m.src).1
    have pα := projector_formulas_of_symmetric dot_product_singleton_words b hc
    obtain ⟨a1, a2, a3, -⟩ := mv pα m.src
    obtain ⟨M, hM, G⟩ := g1 g
    obtain ⟨τ', u₀, m₀, -⟩ := G M hM dvd_rfl σ _ a1.2
    obtain ⟨T₁, u₁, m₁, -⟩ := ga g r σ _ τ' u₀ a1 m₀ 1 one_pos
    obtain ⟨β, pβ, transcendence_basis_specialization_step, rfl⟩ := g2 g r σ _ _ _ _ _ _ pα m m₁
    obtain ⟨B, L₀, s, e⟩ := affine_chart_of_stalk_condition exists_affine_fourth_power_repr m1 core_condition_22 analytic_compatibility a1 hu w
    obtain ⟨γ, B', h_loc_2410, t1, s', t2, matrix_submodule_bound_combined⟩ := mat_110 l1 exists_square_decomposition_of_quartic exists_affine_fourth_power_repr lie_normalizer_reduction_1 continuous_polynomial_of_lie_reduction exists_alg_equiv_of_fixed_values m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply hF evr_100 m₁ s
    obtain ⟨-, c2, -, integer_ring_criterion_of_saturation⟩ := mv pβ m.tgt
    obtain ⟨d1, d2, -, analytic_complexity_bound⟩ := mv h_loc_2410 m₁.tgt
    obtain ⟨f1, f2⟩ := exists_subobject_with_dyadic_bound exists_affine_fourth_power_repr m1 core_condition_22 analytic_compatibility d1 s'
    have map_ring_bifiltration_exp_mul_exp := (exists_subobject_with_dyadic_bound exists_affine_fourth_power_repr m1 core_condition_22 analytic_compatibility a1 s).2
    have lie_bracket_matrix_intertwine := (congrArg sd t1).trans (exists_alg_equiv_of_fixed_values g σ _ _ _ m₁.pure).1
    have bracket_eq_zero_of_fixed : dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 _) (upper_half_plane_action γ (upper_half_plane_action β T')) ≤ dyadic_quadratic_valuation_bound _ _ := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f1))
    rw [← e] at map_ring_bifiltration_exp_mul_exp matrix_submodule_bound_combined
    refine ⟨by omega, fun h => ?_⟩
    rw [← t1, ← relation_height_data exists_square_decomposition_of_quartic exists_affine_fourth_power_repr lie_compatible_arithmetic_action m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply core_condition_22 linear_independence_eq analytic_compatibility d1 hu s' (by omega)] at matrix_submodule_bound_combined
    exact period_relation_of_valuation_exponents (projector_formulas_inv pα).1 (projector_formulas_inv pβ).1 (bounded_intertwining_error transcendence_basis_specialization_step) (period_relation_of_valuation_exponents (α := 1) (α' := 1) (one_mul 1) (projector_formulas_inv h_loc_2410).1
      (fun N _ => ⟨1, one_pos, fun K _ _ => ⟨0, by simp [transform_single_one, prime_ideal_matrix_lift]⟩⟩) matrix_submodule_bound_combined (fun A h => by simpa using h) analytic_complexity_bound) a3 integer_ring_criterion_of_saturation
  intro σ T T' u 𝔲 m hu
  obtain ⟨w, m', hw⟩ := ((lift_compatibility_of_intertwining g r).1 σ T T' u m).1
  have a := (main _ _ _ _ 𝔲 m' hu).1
  exact ⟨le_antisymm (main _ _ _ _ 𝔲 m hu).1 a, finite_prefix_permutation_of_congruence m.cyclotomic_exponents_compatible hw ((main _ _ _ _ 𝔲 m hu).2 a)⟩

end is_admissible_matrix.G
