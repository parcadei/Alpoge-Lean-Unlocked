import P.MulVecEqZeroOfDetNeZero_M85021
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.G
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 (period_point_functional L rel_101 intertwining_condition integral_block_form block_matrix_data assemble_complex_blocks matrix_index_list_1 lie_word_functional_list prime_dvd_of_deriv_eq_zero_of_residue_eq_zero siegel_lattice_integrality com_124 prime_ideal_matrix_lift adjoint_orbit_functions conjugate_period_lattice_iff_local matrix_congruent_iff_map_eq approximate_translations_of_small_range galois_level_compatibility_iff WeightedIrreducibilityBounds has_normalized_inverse_data index_matrix analytic_index_matrix symplectic_form_chart)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)} {u : ℕ → upper_half_plane_relation (g + r) ℤ}

def intermediate_field_of_polynomial_hypotheses {a b : Type} (X : Matrix a b ℚ) : Matrix a b ℂ := X.map (Rat.castHom ℂ)
theorem complexify_rational_matrix {a b : Type} (X : Matrix a b ℚ) : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio X) = intermediate_field_of_polynomial_hypotheses X := by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, intermediate_field_of_polynomial_hypotheses]
theorem cast_matrix_lift_eq {a b : Type} (X : Matrix a b ℤ) : intermediate_field_of_polynomial_hypotheses (X.map Int.cast) = prime_ideal_matrix_lift X := by ext; simp [prime_ideal_matrix_lift, intermediate_field_of_polynomial_hypotheses]
theorem matrix_lift_mul_2 {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) : intermediate_field_of_polynomial_hypotheses (X * Y) = intermediate_field_of_polynomial_hypotheses X * intermediate_field_of_polynomial_hypotheses Y := Matrix.map_mul
theorem real_matrix_map_mul {a b c : Type} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) : exists_nonzero_twisted_power_sum (X * Y) = exists_nonzero_twisted_power_sum X * exists_nonzero_twisted_power_sum Y :=
  Matrix.map_mul (f := ofRealHom)
theorem complexify_matrix_rat_smul {a b : Type} (q : ℚ) (X : Matrix a b ℚ) : intermediate_field_of_polynomial_hypotheses (q • X) = (q : ℂ) • intermediate_field_of_polynomial_hypotheses X := by ext; simp [intermediate_field_of_polynomial_hypotheses]
theorem rational_matrix_lift_add {a b : Type} (X Y : Matrix a b ℚ) : intermediate_field_of_polynomial_hypotheses (X + Y) = intermediate_field_of_polynomial_hypotheses X + intermediate_field_of_polynomial_hypotheses Y := by ext; simp [intermediate_field_of_polynomial_hypotheses]
theorem matrix_map_sub {a b : Type} (X Y : Matrix a b ℚ) : intermediate_field_of_polynomial_hypotheses (X - Y) = intermediate_field_of_polynomial_hypotheses X - intermediate_field_of_polynomial_hypotheses Y := by ext; simp [intermediate_field_of_polynomial_hypotheses]
theorem rat_matrix_map_injective {a b : Type} {X Y : Matrix a b ℚ} (h : intermediate_field_of_polynomial_hypotheses X = intermediate_field_of_polynomial_hypotheses Y) : X = Y := by
  ext i j; exact (Rat.castHom ℂ).injective (congrFun (congrFun h i) j)
theorem matrix_eq_of_twisted_sums {a b : Type} {X Y : Matrix a b ℝ} (h : exists_nonzero_twisted_power_sum X = exists_nonzero_twisted_power_sum Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem complexify_symplectic_matrix : intermediate_field_of_polynomial_hypotheses (J (Fin g) ℚ) = com_124 (J (Fin g) ℤ) := by rw [← number_field_prime_condition_16.map_symplectic_form_rat_1]; exact cast_matrix_lift_eq _
theorem complexify_symplectic_form_eq : exists_nonzero_twisted_power_sum (J (Fin g) ℝ) = com_124 (J (Fin g) ℤ) := by rw [← number_field_prime_condition_16.map_symplectic_matrix_real]; exact number_field_prime_condition_16.transform_eq_complexification _
theorem constant_matrix_has_normalized_inverse {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : has_normalized_inverse_data fun _ => intermediate_field_of_polynomial_hypotheses X := by
  obtain ⟨N, hN, m, h⟩ := number_field_prime_condition_16.bounded_ideal_neighborhood_rat_cast fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem theta_relation_of_weighted_norm {a b : Type} {X : Matrix a b ℂ} (h : has_normalized_inverse_data fun _ => X) : ∃ Y, X = intermediate_field_of_polynomial_hypotheses Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h 0
  exact ⟨(D : ℚ)⁻¹ • Z.map Int.cast, by
    rw [complexify_matrix_rat_smul, cast_matrix_lift_eq, ← e, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem matrix_extension_block_formula (γ : upper_half_plane_relation g ℚ) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) : mul_vec_eq_zero_of_det_ne_zero (intermediate_field_of_polynomial_hypotheses (rel_index_bound_and_finite_cover γ b c)) = assemble_complex_blocks (J (Fin g) ℤ) (intermediate_field_of_polynomial_hypotheses γ) (intermediate_field_of_polynomial_hypotheses b) (intermediate_field_of_polynomial_hypotheses c) := by
  have : mul_vec_eq_zero_of_det_ne_zero (rel_index_bound_and_finite_cover γ b c) = block_matrix_data γ b (-(bᵀ * J (Fin g) ℚ * γ)) 1 (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b)) := by
    rw [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, reindex_roundtrip, block_matrix_data, one_smul]
  refine (congrArg intermediate_field_of_polynomial_hypotheses this).trans ((number_field_prime_condition_16.map_matrix_mul_2 _ _ _ _ _ _).trans ?_)
  rw [assemble_complex_blocks, map_one, ← complexify_symplectic_matrix]
  congr 1 <;> (ext; simp [intermediate_field_of_polynomial_hypotheses, mul_apply])
theorem symmetric_period_translation (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {γ : upper_half_plane_relation g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : is_projective_tensor_power g r ℚ)
    {c : IteratedIdealBounds r ℚ} (hc : c.IsSymm) : upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = upper_half_plane_action γ (local_component_lifting T) ∧
      exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T)) = intermediate_field_of_polynomial_hypotheses γ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) + intermediate_field_of_polynomial_hypotheses b ∧ is_semisimple_ad_of_commuting (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = is_semisimple_ad_of_commuting T + (intermediate_field_of_polynomial_hypotheses c + (2 : ℂ)⁻¹ •
        ((intermediate_field_of_polynomial_hypotheses γ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))ᵀ * com_124 (J (Fin g) ℤ) * intermediate_field_of_polynomial_hypotheses b - (intermediate_field_of_polynomial_hypotheses b)ᵀ * com_124 (J (Fin g) ℤ) * (intermediate_field_of_polynomial_hypotheses γ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)))) := by
  obtain ⟨a1, a2, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  have e := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ a2).2.2.2.2 γ hγ b c hc
  rw [a1] at e
  have auxiliary_polynomial_substitution_1 : (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)).IsSymm := (hc.map _).add (IsSymm.smul (by
    generalize toR γ * elliptic_quotient_parameter T = q
    simp [IsSymm, bilinear_operation_bound, J_transpose, Matrix.mul_assoc, sub_eq_add_neg, add_comm]) _)
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ (number_field_prime_condition_16.symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic hγ hT.2).1 (toR γ * elliptic_quotient_parameter T + exists_positive_trace_ratio b) _ (a2.add (auxiliary_polynomial_substitution_1.map ofReal))
  have x : intermediate_field_of_polynomial_hypotheses γ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) = exists_nonzero_twisted_power_sum (toR γ * elliptic_quotient_parameter T) := by rw [real_matrix_map_mul, ← complexify_rational_matrix]; rfl
  rw [e, x]
  refine ⟨c1, c2, (congrArg exists_nonzero_twisted_power_sum curve_point_vanishing_of_fiber_hypotheses).trans ?_, integer_ring_criterion_of_saturation.trans (congrArg _ ?_)⟩
  · ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, intermediate_field_of_polynomial_hypotheses]
  · rw [← complexify_symplectic_form_eq]
    generalize toR γ * elliptic_quotient_parameter T = q
    ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, intermediate_field_of_polynomial_hypotheses, bilinear_operation_bound, mul_apply]
theorem semisimple_parameter_injective (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) (a : local_component_lifting T = local_component_lifting T') (b : exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) = exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T'))
    (c : is_semisimple_ad_of_commuting T = is_semisimple_ad_of_commuting T') : T = T' := by
  rw [← ((ad_cube_apply_eq_ad_apply g r).1 T hT).1, a, matrix_eq_of_twisted_sums b, c, ((ad_cube_apply_eq_ad_apply g r).1 T' hT').1]
theorem quadratic_matrix_intertwining_identity {G : ℕ} {u u' : ℕ → upper_half_plane_relation G ℤ} (c : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N'))
    (c' : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u' N) (u' N')) {α β : upper_half_plane_relation G ℚ}
    (h : WeightedIrreducibilityBounds fun K => com_124 (u' K) * intermediate_field_of_polynomial_hypotheses α - intermediate_field_of_polynomial_hypotheses β * com_124 (u K)) : ScaledFiltrationCompatibility u u' α β := by
  obtain ⟨D, A, hD, hA⟩ := number_field_prime_condition_16.exists_common_denominator_of_transcendental α
  obtain ⟨E, B, hE, hB⟩ := number_field_prime_condition_16.exists_common_denominator_of_transcendental β
  refine ⟨E * D, (E : ℤ) • A, (D : ℤ) • B, by positivity, by rw [number_field_prime_condition_16.rational_matrix_int_smul, hA, smul_smul]; norm_cast,
    by rw [number_field_prime_condition_16.rational_matrix_int_smul, hB, smul_smul, mul_comm]; norm_cast, fun N hN => ?_⟩
  obtain ⟨K, hK, h⟩ := h N hN
  have p : 0 < K * N := by positivity
  obtain ⟨Z, e⟩ := h (K * N) p (Dvd.intro _ rfl)
  have a : prime_ideal_matrix_lift A = (D : ℂ) • intermediate_field_of_polynomial_hypotheses α := by rw [← cast_matrix_lift_eq]; exact (congrArg intermediate_field_of_polynomial_hypotheses hA).trans (complexify_matrix_rat_smul _ _)
  have b : prime_ideal_matrix_lift B = (E : ℂ) • intermediate_field_of_polynomial_hypotheses β := by rw [← cast_matrix_lift_eq]; exact (congrArg intermediate_field_of_polynomial_hypotheses hB).trans (complexify_matrix_rat_smul _ _)
  have := conjugate_period_lattice_iff_local.1 (number_field_prime_condition_16.matrix_congruence_of_lift_eq (A := u' (K * N) * (E : ℤ) • A) (B := (D : ℤ) • B * u (K * N)) (N := N)
    (Z := (E * D : ℤ) • Z) (by
      simp only [number_field_prime_condition_16.matrix_lift_mul, number_field_prime_condition_16.matrix_lift_int_smul, a, b, smul_comm (N : ℂ), ← e, mul_smul_comm, smul_mul_assoc]
      change _ • _ • (com_124 _ * _) - _ • _ • (_ * com_124 _) = _
      push_cast; module))
  rw [map_mul, map_mul, ← conjugate_period_lattice_iff_local.1 (c N _ p (Dvd.intro_left _ rfl)), ← conjugate_period_lattice_iff_local.1 (c' N _ p (Dvd.intro_left _ rfl)),
    ← map_mul, ← map_mul] at this
  exact conjugate_period_lattice_iff_local.2 this
theorem matrix_transform_mul (A B C D : upper_half_plane_relation (g + r) ℂ) : mul_vec_eq_zero_of_det_ne_zero (A * B - C * D) = mul_vec_eq_zero_of_det_ne_zero A * mul_vec_eq_zero_of_det_ne_zero B - mul_vec_eq_zero_of_det_ne_zero C * mul_vec_eq_zero_of_det_ne_zero D := by
  rw [← block_projection_mul, ← block_projection_mul]; rfl
theorem matrix_relation_congruence {a b : Type} [Fintype a] {N : ℕ} {X Y : Matrix a a ℤ} (h : number_field_prime_condition_16.integer_matrix_congruence N X Y) (D : Matrix a b ℤ) :
    number_field_prime_condition_16.integer_matrix_congruence N (Dᵀ * X * D) (Dᵀ * Y * D) := matrix_congruent_iff_map_eq.2 (by simp only [Matrix.map_mul]; rw [matrix_congruent_iff_map_eq.1 h])
theorem weighted_irreducibility_of_det {X : ℕ → upper_half_plane_relation (g + r) ℂ} (h : WeightedIrreducibilityBounds fun K => mul_vec_eq_zero_of_det_ne_zero (X K)) : WeightedIrreducibilityBounds X :=
  (h.cont_diff_at_smul_fderiv_apply (fun i _ => (spe_100 g r).symm i) fun _ j => (spe_100 g r).symm j).congr fun K _ => by ext; simp [mul_vec_eq_zero_of_det_ne_zero]
theorem complex_matrix_eq_inv_smul {α : upper_half_plane_relation g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {D : ℕ} (hD : 0 < D) {A : upper_half_plane_relation g ℤ}
    (hA : exists_derivation_over_algebraic_extension A = (D : ℚ) • α) : Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ ∧ intermediate_field_of_polynomial_hypotheses α = (D : ℂ)⁻¹ • com_124 A :=
  ⟨number_field_prime_condition_16.integral_matrix_transform_injective (by
    rw [number_field_prime_condition_16.germ_value_mul, number_field_prime_condition_16.germ_value_mul, number_field_prime_condition_16.matrix_extension_transpose, number_field_prime_condition_16.rational_matrix_int_smul, number_field_prime_condition_16.map_symplectic_form_rat_1, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast), by
    rw [show com_124 A = (D : ℂ) • intermediate_field_of_polynomial_hypotheses α from (cast_matrix_lift_eq A).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses hA).trans (complexify_matrix_rat_smul _ _)),
      inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem analytic_condition_of_span_reduction (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (hF : analytic_continuation_hypothesis_1) (evr_100 : vector_submodule_of_matrix) : polynomial_atlas_evaluation_condition := by
  intro g r σ T T' T'' u u'' α hα m m''
  obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((dot_product_singleton_words g r).1 ℚ).1 α).1 hα
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := symmetric_period_translation exists_square_decomposition_of_quartic ad_cube_apply_eq_ad_apply m.src hγ b hc
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, transcendence_basis_specialization_step⟩, e⟩ := number_field_prime_condition_16.group_condition_of_nondegenerate_matrix l1 exists_square_decomposition_of_quartic g σ _ _ _ _ _ γ hγ m.pure (a2 ▸ m''.pure)
  obtain ⟨b', hb'⟩ : ∃ b', exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T'') = intermediate_field_of_polynomial_hypotheses β * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T') + b' := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c', hc'⟩ : ∃ c', is_semisimple_ad_of_commuting T'' = is_semisimple_ad_of_commuting T' + (c' + (2 : ℂ)⁻¹ • ((intermediate_field_of_polynomial_hypotheses β * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T'))ᵀ * com_124 (J (Fin g) ℤ) * b' -
    b'ᵀ * com_124 (J (Fin g) ℤ) * (intermediate_field_of_polynomial_hypotheses β * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T')))) := ⟨is_semisimple_ad_of_commuting T'' - is_semisimple_ad_of_commuting T' - _, by rw [sub_add_cancel, add_sub_cancel]⟩
  have sc : c'.IsSymm := by
    have hO : (com_124 (J (Fin g) ℤ))ᵀ = -com_124 (J (Fin g) ℤ) := by rw [← number_field_prime_condition_16.complexify_transpose_1, J_transpose, map_neg]
    rw [← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc'
    rw [← hc']
    refine (((ad_cube_apply_eq_ad_apply g r).1 _ m''.tgt).2.1.sub (IsSymm.smul ?_ _)).sub ((ad_cube_apply_eq_ad_apply g r).1 _ m.tgt).2.1
    generalize intermediate_field_of_polynomial_hypotheses β * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T') = q
    simp [IsSymm, hO, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := number_field_prime_condition_16.root_translation_comparison (approximate_translations_of_small_range l1 m.pure.src) (approximate_translations_of_small_range l1 m''.pure.src) (approximate_translations_of_small_range l1 m.pure.tgt) (approximate_translations_of_small_range l1 m''.pure.tgt)
    (projective_interpolant hF m''.pure.src) (projective_interpolant hF m''.pure.tgt) (homogeneous_relation_matrix evr_100 m) (homogeneous_relation_matrix evr_100 m'') hD (complex_matrix_eq_inv_smul hγ hD hA).1
    (by rw [a2, ← number_field_prime_condition_16.to_real_int_matrix, hA, number_field_prime_condition_16.to_real_rat_smul, smul_mul_assoc, mul_smul_comm, (number_field_prime_condition_16.symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic hγ m.pure.src).2])
    (complex_matrix_eq_inv_smul hβ hD hB).1 (by simp only [← projection_eq_of_decomposition]; exact transcendence_basis_specialization_step) (complex_matrix_eq_inv_smul hγ hD hA).2 (complex_matrix_eq_inv_smul hβ hD hB).2 (represents_uniformized_map_base_change _) (represents_uniformized_map_base_change _)
    (represents_uniformized_map_base_change _) (constant_matrix_has_normalized_inverse b) (constant_matrix_has_normalized_inverse c) (hc.map _) sc a3 le_one_sub_inv_mul hb' hc'
  obtain ⟨b', rfl⟩ := theta_relation_of_weighted_norm p1
  obtain ⟨c', rfl⟩ := theta_relation_of_weighted_norm p2
  have sc' : c'.IsSymm := rat_matrix_map_injective sc
  obtain ⟨d1, d2, d3, analytic_complexity_bound⟩ := symmetric_period_translation exists_square_decomposition_of_quartic ad_cube_apply_eq_ad_apply m.tgt hβ b' sc'
  exact ⟨_, (((dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨β, hβ, b', c', sc', rfl⟩, quadratic_matrix_intertwining_identity m.cyclotomic_exponents_compatible m''.cyclotomic_exponents_compatible (weighted_irreducibility_of_det (projection_eq_of_bracket_eq_zero.congr fun K _ =>
      (matrix_transform_mul _ _ _ _).trans (by rw [matrix_extension_block_formula, matrix_extension_block_formula]; rfl))),
    semisimple_parameter_injective ad_cube_apply_eq_ad_apply m''.tgt d1 (e.trans d2.symm) (hb'.trans d3.symm) (hc'.trans analytic_complexity_bound.symm)⟩
theorem conjugate_lift_refl (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (evr_100 : vector_submodule_of_matrix) (γ : GermExpressionBound (g + r)) (hγ : laurent_series_compatible γ) (h4 : congruent_at_prime 4 (algebraic_descent_of_valuation_tests γ.1) 1)
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : ConjugateLiftConditions (RingEquiv.refl ℂ) T (arithmeticAction_1 γ.1 T) fun _ => γ.1 := by
  obtain ⟨exists_coordinate_slice_degree_lt_three, γ₀, -, -, e0, -⟩ := (dot_product_singleton_words g r).2.2.1 γ hγ
  obtain ⟨δ, hδ, b, c, hc, e⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 exists_coordinate_slice_degree_lt_three
  obtain rfl : exists_derivation_over_algebraic_extension γ₀.1 = δ := by rw [← (((dot_product_singleton_words g r).1 ℚ).2.2 δ hδ b c).1, ← e, e0]; rfl
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := symmetric_period_translation exists_square_decomposition_of_quartic ad_cube_apply_eq_ad_apply hT hδ b hc
  rw [← e, ← (exists_square_decomposition_of_quartic _).1] at a1 a2 a3 le_one_sub_inv_mul
  obtain ⟨κ, hκ, h⟩ := number_field_prime_condition_16.quadratic_matrix_transformation l1 exists_square_decomposition_of_quartic γ₀ (τ := local_component_lifting T) hT.2 (number_field_prime_condition_16.eliminant_invariant_of_congruent l1 (N := 2) (Or.inl (e0 ▸ h4)))
  have q0 : intermediate_field_of_polynomial_hypotheses (exists_derivation_over_algebraic_extension γ₀.1) = com_124 γ₀.1 := cast_matrix_lift_eq _
  have e1 : com_124 (mul_vec_eq_zero_of_det_ne_zero γ.1) = assemble_complex_blocks (J (Fin g) ℤ) (com_124 γ₀.1) (intermediate_field_of_polynomial_hypotheses b) (intermediate_field_of_polynomial_hypotheses c) := by
    rw [← q0, ← matrix_extension_block_formula, ← e]; exact congrArg mul_vec_eq_zero_of_det_ne_zero (cast_matrix_lift_eq γ.1).symm
  refine conjugate_lift_conditions_of_matrix_data l1 evr_100 hT a1 ⟨number_field_prime_condition_16.theta_conjugacy_identity ?_ ⟨κ, hκ, fun y => ?_⟩, fun _ j => funext fun a => ?_⟩
  · have := congrArg mul_vec_eq_zero_of_det_ne_zero (SymplecticGroup.mem_iff'.1 γ.2)
    rwa [block_projection_mul, block_projection_mul, symplectic_matrix_block_restriction] at this
  · rw [a2, a3, le_one_sub_inv_mul, e1, q0, assemble_complex_blocks, number_field_prime_condition_16.symplectic_translation_correction symplectic_form_chart (by
      rw [← number_field_prime_condition_16.complexify_transpose_1, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 γ₀.2]), ← (exists_square_decomposition_of_quartic _).1, rel_101, rel_101, number_field_prime_condition_16.translation_operator_apply,
      number_field_prime_condition_16.translation_operator_apply, h]
    ring
  · refine Int.cast_injective (α := ℂ) ((congrFun (congrFun e1 _) a).trans ((congrFun (number_field_prime_condition_16.block_matrix_height_condition _ _ _ _ _ j) a).trans ?_))
    simp [Pi.single_apply]
theorem exists_compatible_descent_lift (l1 : coefficientNorm_1) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (evr_100 : vector_submodule_of_matrix) (m : ConjugateLiftConditions σ T T' u) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℤ) :
    ∃ u', ConjugateLiftConditions σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, algebraic_descent_of_valuation_tests (u' N) = algebraic_descent_of_valuation_tests (u N) ∧ (u' N).submatrix (spe_100 g r' ∘ .inl) (spe_100 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (spe_100 g r ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr) * D := by
  have X := homogeneous_relation_matrix evr_100 m
  obtain ⟨κ, V⟩ := X.am.val
  obtain ⟨-, h, l⟩ := X.period_embedding_of_projective_criterion (approximate_translations_of_small_range l1 m.pure.tgt) V
  have p : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, _ := fun T hT => (ad_cube_apply_eq_ad_apply g r').2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T * exists_positive_trace_ratio (D.map Int.cast))
    ((exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (D.map Int.cast)))ᵀ * is_semisimple_ad_of_commuting T * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (D.map Int.cast))) (by
      simp [IsSymm, ((ad_cube_apply_eq_ad_apply g r).1 T hT).2.1.eq, Matrix.mul_assoc])
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -⟩ := p T m.src
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := p T' m.tgt
  obtain ⟨k, M⟩ := number_field_prime_condition_16.compatible_matrix_sequence h (approximate_translations_of_small_range l1 m.pure.tgt) V.1 (fun N N' a b => by
      have x : number_field_prime_condition_16.integer_matrix_congruence N (index_matrix (mul_vec_eq_zero_of_det_ne_zero (u N))) (index_matrix (mul_vec_eq_zero_of_det_ne_zero (u N'))) := fun i j => X.am.cyclotomic_exponents_compatible N N' a b _ _
      have y : number_field_prime_condition_16.integer_matrix_congruence N (analytic_index_matrix (mul_vec_eq_zero_of_det_ne_zero (u N))) (analytic_index_matrix (mul_vec_eq_zero_of_det_ne_zero (u N'))) := fun i j => X.am.cyclotomic_exponents_compatible N N' a b _ _
      simp only [matrix_congruent_iff_map_eq, Matrix.map_mul, matrix_congruent_iff_map_eq.1 x, matrix_congruent_iff_map_eq.1 y, and_self])
    (fun N hN => by
      obtain ⟨-, -, -, -, x⟩ := X.exists_extension_matrix_data symplectic_form_chart hN
      have := matrix_relation_congruence x D
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc] using this) (l.pull D)
  refine ⟨_, reindex_block_matrix l1 evr_100 a1 c1 (by rw [coordinate_lift_compatibility, a2, a3, le_one_sub_inv_mul, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, real_matrix_map_mul, real_matrix_map_mul, complexify_rational_matrix, cast_matrix_lift_eq]; exact M),
    fun N => ⟨by rw [projection_eq_of_decomposition, projection_eq_of_decomposition, reindex_roundtrip]; rfl, ?_⟩⟩
  exact (congrArg index_matrix (reindex_roundtrip _)).trans rfl

end is_admissible_matrix.G
