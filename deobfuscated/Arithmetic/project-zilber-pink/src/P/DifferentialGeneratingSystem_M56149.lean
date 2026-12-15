import P.EvalAevalSumOption_M44636
import P.IntegralMatrixInv_M70280
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem map_block_minor_matrix {R R' : Type} [Field R] [Field R'] (f : R →+* R') (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R)
    (v' : Matrix (Fin r) (power_series_order_ideal g) R) (S c d : IteratedIdealBounds r R) :
    (eval_sum_elim_eq_algebra_map_mul a v v' S c d).map f = eval_sum_elim_eq_algebra_map_mul (a.map f) (v.map f) (v'.map f) (S.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
  simp only [eval_sum_elim_eq_algebra_map_mul, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp
theorem to_complex_one : is_admissible_matrix.toC (1 : upper_half_plane_relation g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rational_extension_finite_cover_identity (v : is_projective_tensor_power g r ℚ) (s : IteratedIdealBounds r ℚ) : is_admissible_matrix.toC (rel_index_bound_and_finite_cover 1 v s) = rel_index_bound_and_finite_cover 1 (v.map Rat.cast) (s.map Rat.cast) := by
  have h : (vᵀ * J (Fin g) ℚ).map (Rat.cast : ℚ → ℂ) = (v.map (Rat.cast : ℚ → ℂ))ᵀ * J (Fin g) ℂ :=
    map_mul_symplectic_form (Rat.castHom ℂ).toAddMonoidHom vᵀ
  have o : (1 : IteratedIdealBounds r ℚ).map (Rat.castHom ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine (map_block_minor_matrix (Rat.castHom ℂ) _ _ _ _ _ _).trans ?_
  rw [rel_index_bound_and_finite_cover, o, ← h, ← rat_cast_matrix_mul, Matrix.mul_one, Matrix.mul_one]
  congr 1
  · exact to_complex_one
  · ext i j; simp
  · ext i j; simp
theorem complexification_integral_matrix {G : ℕ} (γ : GermExpressionBound G) : is_admissible_matrix.toC (exists_derivation_over_algebraic_extension γ.1) = integral_matrix_over_ring ℂ γ := by ext i j; simp [is_admissible_matrix.toC, exists_derivation_over_algebraic_extension, integral_matrix_over_ring]

structure DifferentialGeneratingSystem (α α' : upper_half_plane_relation (g + r) ℚ) : Prop where
  exists_coordinate_slice_degree_lt_three : map_matrix_projector_formulas α
  mul : α * α' = 1
  conj : ∀ t a x (S : IteratedIdealBounds r ℂ), PlaceSpecialization a → S.IsSymm → ∃ x' S', S'.IsSymm ∧
    is_admissible_matrix.toC α * bounded_aeval_of_common_denominator t a x S * is_admissible_matrix.toC α' = bounded_aeval_of_common_denominator t a x' S'
theorem exists_fraction_of_adjoin_eq (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (v : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm) : DifferentialGeneratingSystem (rel_index_bound_and_finite_cover 1 v s) (rel_index_bound_and_finite_cover 1 (-v) (-s)) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (dot_product_singleton_words g r).1 ℚ
  have h : rel_index_bound_and_finite_cover 1 v s * rel_index_bound_and_finite_cover 1 (-v) (-s) = 1 := by
    rw [(ad_mul_vec_eq_inclusion_mul_ad_mul_projection 1 (one_mem _) v s).2.1, ← tensor_power_pairing_eq, Matrix.one_mul, Matrix.one_mul, map_neg, tensor_power_pairing_eq, bilinear_self_eq_zero,
      add_neg_cancel, add_neg_cancel, neg_zero, smul_zero, add_zero, mul_106]
  refine ⟨(shifted_commutator_sandwich_eq_zero _).2 ⟨1, one_mem _, v, s, hs, rfl⟩, h, fun t a x S ha hS => ⟨_, _, ?_, by
    rw [rational_extension_finite_cover_identity v s, ((((dot_product_singleton_words g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 t a x S ha), ← rational_extension_finite_cover_identity, Matrix.mul_assoc, ← to_complex_mul,
      h, to_complex_one, Matrix.mul_one, inv_one, Matrix.mul_one, Matrix.one_mul a]⟩⟩
  exact ((hS.add (transpose_bilinear_operation m1 _ _)).sub ((transpose_bilinear_operation m1 _ _).smul _)).add ((hs.map _).smul _)
theorem integral_extension_of_valuation_gap (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (v : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm) :
    ∃ α', DifferentialGeneratingSystem (rel_index_bound_and_finite_cover 1 v s) α' ∧ DifferentialGeneratingSystem α' (rel_index_bound_and_finite_cover 1 v s) :=
  ⟨_, exists_fraction_of_adjoin_eq m1 dot_product_singleton_words v hs, by simpa only [neg_neg] using exists_fraction_of_adjoin_eq m1 dot_product_singleton_words (-v) hs.neg⟩
theorem DifferentialGeneratingSystem.phi_algebra_map_mul {α α' : upper_half_plane_relation (g + r) ℚ} (h : DifferentialGeneratingSystem α α') : is_admissible_matrix.toC α * is_admissible_matrix.toC α' = 1 := by rw [← to_complex_mul, h.mul, to_complex_one]
def exists_alg_equiv_of_fixed_values {K : Type} [Field K] (a a' : upper_half_plane_relation g K) : upper_half_plane_relation g K →ₗ[K] upper_half_plane_relation g K :=
  LinearMap.mulRight K a' ∘ₗ LinearMap.mulLeft K a
theorem matrix_action_eq_conjugation {K : Type} [Field K] (a a' y : upper_half_plane_relation g K) : exists_alg_equiv_of_fixed_values a a' y = a * y * a' := rfl
theorem local_matrix_data_mul_1 {K : Type} [Field K] {a a' : upper_half_plane_relation g K} (h : a' * a = 1) (y z : upper_half_plane_relation g K) :
    exists_alg_equiv_of_fixed_values a a' (y * z) = exists_alg_equiv_of_fixed_values a a' y * exists_alg_equiv_of_fixed_values a a' z := by
  simp only [matrix_action_eq_conjugation, Matrix.mul_assoc, ← Matrix.mul_assoc a' a, h, Matrix.one_mul]
theorem subspace_image_inverse {K : Type} [Field K] {a a' : upper_half_plane_relation g K} (h : a * a' = 1) (y : upper_half_plane_relation g K) : exists_alg_equiv_of_fixed_values a a' (exists_alg_equiv_of_fixed_values a' a y) = y := by
  simp only [matrix_action_eq_conjugation, Matrix.mul_assoc, ← Matrix.mul_assoc a a', h, Matrix.one_mul, Matrix.mul_one]
theorem complexification_preserves_subspace_action (a a' y : upper_half_plane_relation g ℚ) : is_admissible_matrix.toC (exists_alg_equiv_of_fixed_values a a' y) = exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC a) (is_admissible_matrix.toC a') (is_admissible_matrix.toC y) := by
  rw [matrix_action_eq_conjugation, matrix_action_eq_conjugation, to_complex_mul, to_complex_mul]

theorem symmetric_block_specialization (m1 : block_coordinate_linearity_and_recovery) {Γ : Subgroup (GermExpressionBound (g + r))} {A : upper_half_plane_relation (g + r) ℚ} (h : SequenceAlgebraTarget Γ A) (V : Submodule ℂ (upper_half_plane_relation (g + r) ℂ))
    {t : ℂ} {a : upper_half_plane_relation g ℂ} {v : is_projective_tensor_power g r ℂ} {S : IteratedIdealBounds r ℂ} (ha : PlaceSpecialization a) (hS : S.IsSymm)
    (hV : ∀ γ ∈ Γ, period_relation_action ℂ γ (bounded_aeval_of_common_denominator t a v S) - bounded_aeval_of_common_denominator t a v S ∈ V) : is_admissible_matrix.toC A * bounded_aeval_of_common_denominator t a v S - bounded_aeval_of_common_denominator t a v S * is_admissible_matrix.toC A ∈ V := by
  obtain ⟨n, c, γ, hγ, h⟩ := h
  have h1 := mem_of_rational_projections (LinearMap.eqLocus (LinearMap.mulLeft ℂ (is_admissible_matrix.toC A) - LinearMap.mulRight ℂ (is_admissible_matrix.toC A))
    (∑ i, (c i : ℂ) • (exists_alg_equiv_of_fixed_values (integral_matrix_over_ring ℂ (γ i)) (integral_matrix_over_ring ℂ (γ i)⁻¹) - LinearMap.id))) (bounded_aeval_of_common_denominator t a v S) fun l => by
      have h2 := ((m1 g r).2.1 ℚ _ (l t)).2 ⟨_, _, _, finite_span_of_bounded_images l.toAddMonoidHom ha, hS.map _,
        map_block_construction_1 l.toAddMonoidHom t a v S⟩
      have h3 := congrArg (Algebra.linearMap ℚ ℂ).mapMatrix (h _ ⟨h2.1, _, h2.2⟩)
      have e : ∀ x : upper_half_plane_relation (g + r) ℚ, (Algebra.linearMap ℚ ℂ).mapMatrix x = is_admissible_matrix.toC x := fun _ => rfl
      rw [map_sum] at h3
      simp only [map_smul] at h3
      simp only [e, complexify_sub, to_complex_mul, complexification_integral_matrix, ← Rat.cast_smul_eq_qsmul ℂ] at h3
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      exact h3
  rw [LinearMap.mem_eqLocus, LinearMap.sum_apply] at h1
  exact (congrArg (· ∈ V) h1).mpr (V.sum_mem fun i _ => V.smul_mem _ (hV _ (hγ i)))

theorem polynomial_reduction_of_local_bounds : polynomial_filtration_of_measure_continuity := by
  intro m1 dot_product_singleton_words number_field_polynomial_data_2 linear_independence_eq finite_matrix_family_bound_1 g r B Γ 𝔩 𝔫 H M hH h_arg_10383 hUp T hT A hA
  obtain ⟨v₀, s₀, B₁, L, hs, exi_200, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := integral_extension_of_valuation_gap m1 dot_product_singleton_words v₀ hs
  generalize rel_index_bound_and_finite_cover 1 v₀ s₀ = α at *
  have integral_finset : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ exists_alg_equiv_of_fixed_values α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have finite_group_eq : RationalAndLocalMatrixData α' 𝔩 (mk false 𝔫 B₁ L) := fun X => by
    rw [integral_finset, Matrix.inv_eq_right_inv F'.mul, ← matrix_action_eq_conjugation, subspace_image_inverse F.mul]
  have hm : T ∈ theta_coordinate_value_pow_four_transform g r := (M.exists_spanning_field_generators T hT).1.1
  obtain ⟨d1, -, -, k⟩ := number_field_polynomial_data_2 g r T hm
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := k α' F'.exists_coordinate_slice_degree_lt_three
  obtain ⟨x, hx, e⟩ := finite_matrix_family_bound_1 g r 𝔫 B₁ L (upper_half_plane_action α' T) (H.comap (exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α) (is_admissible_matrix.toC α'))) exi_200
    ((((linear_independence_eq g r α' F'.exists_coordinate_slice_degree_lt_three).2.2.2 _ _ finite_group_eq).2.2 T hm).1 (M.exists_spanning_field_generators T hT).1) M.eq_zero_of_orthogonal_brackets
    (fun a ha b hb => by
      rw [Submodule.mem_comap, map_sub, local_matrix_data_mul_1 F'.phi_algebra_map_mul, local_matrix_data_mul_1 F'.phi_algebra_map_mul]
      exact hH _ ha _ hb)
    (fun y hy => by
      obtain ⟨a, v, S, h1, h2, h3, h4⟩ := hUp _ hy
      obtain ⟨v', S', h5, abv_100⟩ := F'.conj 0 a v S h1 h2
      exact ⟨a, v', S', h1, h5, by rw [← abv_100, ← h3, ← matrix_action_eq_conjugation, subspace_image_inverse F'.phi_algebra_map_mul], h4⟩)
    (fun X hX V t a v S ha hS h1 h2 => by
      obtain ⟨v', S', h5, abv_100⟩ := F.conj t a v S ha hS
      have h7 : ∀ x ∈ H, exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α') (is_admissible_matrix.toC α) x ∈ H.comap (exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α) (is_admissible_matrix.toC α')) := fun x hx => by
        rwa [Submodule.mem_comap, subspace_image_inverse F.phi_algebra_map_mul]
      have h_loc_9582 := symmetric_block_specialization m1 (M.span _ ((integral_finset X).1 hX)) (V.comap (exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α') (is_admissible_matrix.toC α))) (t := t) (v := v') ha h5
        fun γ hγ => h_arg_10383 γ hγ _ _ (fun x hx z hz => by
          rw [Submodule.mem_comap, map_sub, local_matrix_data_mul_1 F.phi_algebra_map_mul, local_matrix_data_mul_1 F.phi_algebra_map_mul]
          exact h1 _ (h7 x hx) _ hz) fun x hx => by
          rw [Submodule.mem_comap, map_sub, local_matrix_data_mul_1 F.phi_algebra_map_mul, local_matrix_data_mul_1 F.phi_algebra_map_mul, ← abv_100, ← matrix_action_eq_conjugation, subspace_image_inverse F'.phi_algebra_map_mul]
          exact h2 _ (h7 x hx)
      rwa [Submodule.mem_comap, map_sub, local_matrix_data_mul_1 F.phi_algebra_map_mul, local_matrix_data_mul_1 F.phi_algebra_map_mul, ← abv_100, ← matrix_action_eq_conjugation, complexification_preserves_subspace_action, subspace_image_inverse F'.phi_algebra_map_mul,
        subspace_image_inverse F'.phi_algebra_map_mul] at h_loc_9582)
    (exists_alg_equiv_of_fixed_values α' α A) ((integral_finset _).2 (by rwa [subspace_image_inverse F.mul]))
  refine ⟨_, hx, ?_⟩
  rw [← sub_eq_zero, ← eval_aeval_sum_option, mem_eval_image_iff (number_field_polynomial_data_2 g r _ shifted_commutator_sandwich_eq_zero).1, mul_106, Matrix.inv_eq_right_inv F'.phi_algebra_map_mul, ← matrix_action_eq_conjugation (is_admissible_matrix.toC α'),
    complexification_preserves_subspace_action] at e
  have h1 := congrArg (exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α) (is_admissible_matrix.toC α')) e
  have o : exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α) (is_admissible_matrix.toC α') 1 = 1 := by rw [matrix_action_eq_conjugation, Matrix.mul_one, F.phi_algebra_map_mul]
  rw [local_matrix_data_mul_1 F'.phi_algebra_map_mul, local_matrix_data_mul_1 F'.phi_algebra_map_mul, map_sub, map_sub, map_add, map_smul, o, subspace_image_inverse F.phi_algebra_map_mul, subspace_image_inverse F.phi_algebra_map_mul,
    map_zero] at h1
  rwa [← sub_eq_zero, ← eval_aeval_sum_option, mem_eval_image_iff d1]

theorem exists_symmetric_transfer (m1 : block_coordinate_linearity_and_recovery) (number_field_polynomial_data_2 : upper_half_plane_action_laws) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    ∃ v S, S.IsSymm ∧ transfer_invariant_valuation_predicate T = bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) v S := by
  refine ⟨_, _, IsSymm.sub (IsSymm.smul ?_ _) (((transpose_bilinear_operation m1 _ _).map _).smul _), (number_field_polynomial_data_2 g r T hT).2.2.1⟩
  refine (hT.1.submatrix _).add (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]

theorem analytic_matrix_span : continuous_orbit_condition := by
  intro exists_square_decomposition_of_quartic _ _ m1 dot_product_singleton_words number_field_polynomial_data_2 _ _ g r B Γ 𝔩 𝔫 M T hT h_arg_6425 hB
  obtain ⟨v₀, s₀, B₁, L, hs, exi_200, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := integral_extension_of_valuation_gap m1 dot_product_singleton_words v₀ hs
  generalize rel_index_bound_and_finite_cover 1 v₀ s₀ = α at *
  have integral_finset : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ exists_alg_equiv_of_fixed_values α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hm : ∀ T ∈ B, T ∈ theta_coordinate_value_pow_four_transform g r := fun T hT => (M.exists_spanning_field_generators T hT).1.1
  have hG : ∀ T ∈ B, ∃ v S, exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α) (is_admissible_matrix.toC α') (bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) v S) = transfer_invariant_valuation_predicate T := fun T hT => by
    obtain ⟨v, S, h1, h2⟩ := exists_symmetric_transfer m1 number_field_polynomial_data_2 (hm T hT)
    obtain ⟨v', S', -, h3⟩ := F'.conj I _ v S (place_specialization_of_symmetric_matrix (τ := local_component_lifting T) (hm T hT).2.1) h1
    exact ⟨v', S', by rw [← h3, ← matrix_action_eq_conjugation, subspace_image_inverse F.phi_algebra_map_mul, h2]⟩
  have down : ∀ (𝔨 : Lie (g + r)) a v S, exists_alg_equiv_of_fixed_values (is_admissible_matrix.toC α) (is_admissible_matrix.toC α') (bounded_aeval_of_common_denominator 0 a v S) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔨 → ∀ l : ℂ →ₗ[ℚ] ℚ,
      exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 (a.map l) (v.map l) (S.map l)) ∈ 𝔨 := fun 𝔨 a v S h l => by
    have h1 := mul_vec_mem_of_span h l
    have h2 : (bounded_aeval_of_common_denominator 0 a v S).map l = bounded_aeval_of_common_denominator (l 0) (a.map l) (v.map l) (S.map l) := map_block_construction_1 l.toAddMonoidHom 0 a v S
    rwa [matrix_action_eq_conjugation, is_admissible_matrix.toC, is_admissible_matrix.toC, map_mul_rat_cast_matrix, map_rational_matrix_mul_3, h2, map_zero] at h1
  have h_loc_19016 : ∀ A ∈ 𝔩, is_admissible_matrix.toC A * transfer_invariant_valuation_predicate T - transfer_invariant_valuation_predicate T * is_admissible_matrix.toC A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral h_arg_6425 := fun A hA => by
    obtain ⟨v, S, h1, h2⟩ := exists_symmetric_transfer m1 number_field_polynomial_data_2 (hm T hT)
    rw [h2]
    refine symmetric_block_specialization m1 (M.span A hA) _ (place_specialization_of_symmetric_matrix (τ := local_component_lifting T) (hm T hT).2.1) h1 fun γ hγ => ?_
    have h3 := (hB ((M.der_100 γ hγ).2.1 T hT)).2
    rwa [(exists_square_decomposition_of_quartic _).1, ((number_field_polynomial_data_2 g r T (hm T hT)).2.2.2 _ ((dot_product_singleton_words g r).2.2.1 γ (M.der_100 γ hγ).1).1).2.1, complexification_integral_matrix, integral_matrix_inv,
      h2] at h3
  obtain ⟨l, hl⟩ := exists_rational_linear_retraction
  obtain ⟨v₁, S₁, continuous_matrix_eq⟩ := hG T hT
  have blo_104 : PlaceSpecialization (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) := place_specialization_of_symmetric_matrix (τ := local_component_lifting T) (hm T hT).2.1
  have key : ∀ v ∈ B₁, ∀ S ∈ L, ∃ S', (v = 0 → S' = (2 : ℚ) • S) ∧ S' ∈ L ∧ exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 0 v S') ∈ h_arg_6425 := by
    intro v wed_100 S hS
    have hA := (integral_finset _).1 ((exists_common_denominator_expression m1 exi_200 _).2 ⟨0, 𝔫.zero_mem, v, wed_100, S, hS, rfl⟩)
    have h1 := h_loc_19016 _ hA
    have h2 := (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩).neg_mem ((M.exists_spanning_field_generators T hT).1.2.2 _ hA)
    rw [neg_sub] at h2
    rw [← continuous_matrix_eq, complexification_preserves_subspace_action, ← local_matrix_data_mul_1 F'.phi_algebra_map_mul, ← local_matrix_data_mul_1 F'.phi_algebra_map_mul, ← map_sub, rational_matrix_evaluation_bound, complexify_zero, block_matrix_commutator m1 zero_family_of_tendsto_at_top blo_104,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h1 h2
    have h3 := down _ _ _ _ h1 (l ∘ₗ imLm.restrictScalars ℚ)
    have h4 := down _ _ _ _ h2 (l ∘ₗ imLm.restrictScalars ℚ)
    have e : (0 - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) * v.map (Rat.cast : ℚ → ℂ) + I • v.map (Rat.cast : ℚ → ℂ) - (0 : ℂ) • v₁).map
        (l ∘ₗ imLm.restrictScalars ℚ) = v := by
      rw [← rational_matrix_fixed, ← real_matrix_map_mul]
      ext i j
      simp [exists_nonzero_twisted_power_sum, hl]
    rw [e, Matrix.map_zero _ (map_zero _)] at h3 h4
    obtain ⟨_, -, _, -, S', hS', h5⟩ := (exists_common_denominator_expression m1 exi_200 _).1 ((integral_finset _).2 h4)
    refine ⟨_, fun h0 => ?_, (parameters_eq_of_evaluation_eq m1 h5).2.2 ▸ hS', h3⟩
    rw [h0, map_rat_cast_zero, tensor_pairing_zero_left]
    ext i j
    simpa using hl (2 * S i j)
  have hL : ∀ S ∈ L, exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 0 0 S) ∈ h_arg_6425 := fun S hS => by
    obtain ⟨S', h1, -, h2⟩ := key 0 B₁.zero_mem _ (L.smul_mem (2 : ℚ)⁻¹ hS)
    rwa [h1 rfl, smul_inv_smul₀ two_ne_zero] at h2
  have hV : ∀ v ∈ B₁, ∀ S ∈ L, exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 0 v S) ∈ h_arg_6425 := fun v wed_100 S hS => by
    obtain ⟨S', -, h1, h2⟩ := key v wed_100 S hS
    have h3 := h_arg_6425.add_mem h2 (hL _ (L.sub_mem hS h1))
    rwa [← map_add, block_matrix_add m1, add_zero, add_zero, add_zero, add_sub_cancel] at h3
  let 𝔪 : Lie g :=
    { matrix_subspace_2 g ℚ ⊓ h_arg_6425.toSubmodule.comap (exists_alg_equiv_of_fixed_values α α' ∘ₗ assemble_block_linear_map m1 ℚ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) with
      lie_mem' := fun {x y} hx hy => by
        have h1 : exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 x 0 0) * exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 y 0 0) - exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 y 0 0) * exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 x 0 0) ∈ h_arg_6425 :=
          h_arg_6425.lie_mem hx.2 hy.2
        have h2 : xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * x = 0 := hx.1
        have h3 : yᵀ * J (Fin g) ℚ + J (Fin g) ℚ * y = 0 := hy.1
        rw [← local_matrix_data_mul_1 F'.mul, ← local_matrix_data_mul_1 F'.mul, ← map_sub, specialization_bracket m1 hx.1 hy.1, Matrix.mul_zero, Matrix.mul_zero,
          sub_self, pairing_eq_zero_of_orthogonal] at h1
        refine ⟨?_, h1⟩
        change (x * y - y * x)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (x * y - y * x) = 0
        rw [transpose_sub, transpose_mul, transpose_mul]
        linear_combination (norm := noncomm_ring) yᵀ * h2 - xᵀ * h3 + h2 * y - h3 * x }
  have hn : 𝔫 ≤ 𝔪 := M.least 𝔪 fun T₁ h₁ T₂ h₂ => mem_of_rational_projections _ _ fun l' => by
    refine rat_matrix_mem_extension_iff (U := 𝔪.toSubmodule) ?_
    obtain ⟨w₁, R₁, e₁⟩ := hG T₁ h₁
    obtain ⟨w₂, R₂, e₂⟩ := hG T₂ h₂
    have h1 := (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral h_arg_6425).sub_mem (hB h₂).2 (hB h₁).2
    have h2 := ((M.exists_spanning_field_generators T₁ h₁).2.1 h₂).2
    rw [sub_sub_sub_cancel_right] at h1
    rw [← e₁, ← e₂, ← map_sub, has_complexity_bound_subring m1, sub_self, ← matrix_transform_sub] at h1 h2
    have h3 := down _ _ _ _ h1 (l' ∘ₗ reLm.restrictScalars ℚ)
    obtain ⟨a, ha, v, wed_100, S, hS, h5⟩ := (exists_common_denominator_expression m1 exi_200 _).1 ((integral_finset _).2 (down _ _ _ _ h2 (l' ∘ₗ reLm.restrictScalars ℚ)))
    have abv_100 : (complex_of_rooted_direction_system (local_component_lifting T₂) - complex_of_rooted_direction_system (local_component_lifting T₁)).map l' = a := (parameters_eq_of_evaluation_eq m1 h5).1
    rw [h5] at h3
    have h7 := h_arg_6425.sub_mem h3 (hV v wed_100 S hS)
    rw [← map_sub, has_complexity_bound_subring m1, sub_self, sub_self, sub_self, sub_zero] at h7
    rw [abv_100]
    exact ⟨exi_200.1 a ha, h7⟩
  intro A hA
  obtain ⟨a, ha, v, wed_100, S, hS, e⟩ := (exists_common_denominator_expression m1 exi_200 _).1 ((integral_finset (exists_alg_equiv_of_fixed_values α' α A)).2 (by rwa [subspace_image_inverse F.mul]))
  have h1 : exists_alg_equiv_of_fixed_values α α' (bounded_aeval_of_common_denominator 0 a 0 0) ∈ h_arg_6425 := (hn ha).2
  have h2 := h_arg_6425.add_mem h1 (hV v wed_100 S hS)
  rwa [← map_add, block_matrix_add m1, add_zero, add_zero, zero_add, zero_add, ← e, subspace_image_inverse F.mul] at h2

theorem fixed_of_padic_approximation : polynomial_filtration_of_analytic_hypotheses := by
  intro exists_square_decomposition_of_quartic polynomial_continuity_2 lie_compatible_arithmetic_action c2 dot_product_singleton_words ad_cube_apply_eq_ad_apply g r B Γ 𝔩 𝔫 M ⟨T, hT⟩ γ hγ h4
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := M.der_100 γ hγ
  obtain ⟨bracket_quadratic_form_le, γ₀, -, -, definable_formula_exists_arrays, -⟩ := (dot_product_singleton_words g r).2.2.1 γ p1
  obtain ⟨⟨hm, -⟩, -, ht, hw⟩ := M.exists_spanning_field_generators T hT
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := (dot_product_singleton_words g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (shifted_commutator_sandwich_eq_zero _).1 bracket_quadratic_form_le
  have h5 : γ' = exists_derivation_over_algebraic_extension γ₀.1 := by rw [← (mul_106 γ' h1 b c).1, ← h3, definable_formula_exists_arrays]; rfl
  subst h5
  have abv_100 : local_component_lifting (arithmeticAction_1 γ.1 T) = upper_half_plane_action (exists_derivation_over_algebraic_extension γ₀.1) (local_component_lifting T) := by
    obtain ⟨a1, a2, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hm
    conv_lhs => rw [(exists_square_decomposition_of_quartic _).1, h3, ← a1, ((ad_cube_apply_eq_ad_apply g r).2.1 _ ht.1.1 _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [local_component_lifting, field_range_le_of_ratios_generate]
  rw [← definable_formula_exists_arrays] at projection_eq_of_bracket_eq_zero h4
  have h7 : arithmeticAction_1 γ₀.1 '' SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔫 (local_component_lifting T) = SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔫 (local_component_lifting T) := by
    rw [funext ((exists_square_decomposition_of_quartic g).1 γ₀.1), (((lie_compatible_arithmetic_action g _ h1).2.2 _ _ projection_eq_of_bracket_eq_zero).2.2 _ ht.1.1).2.2.2.1, ← abv_100]
    exact ((polynomial_continuity_2 g 𝔫 _ ht.1).2.1 _ (hw _ (p2 T hT))).2.1
  have h_loc_9582 : algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ) = integral_matrix_over_ring ℂ γ₀ := by rw [integral_matrix_over_ring, integral_matrix_over_ring, definable_formula_exists_arrays]; rfl
  rw [h_loc_9582]
  refine ⟨fun z hz => by rw [← complexification_integral_matrix, ← to_complex_mul, ← to_complex_mul, (c2 g 𝔫 _ γ₀ ht h7).2 h4 z hz], fun a ha => ?_⟩
  rw [integral_matrix_inv]
  refine linear_map_mem_of_span ((is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫).comap (exists_alg_equiv_of_fixed_values (integral_matrix_over_ring ℂ γ₀) (integral_matrix_over_ring ℂ γ₀⁻¹))) (fun A hA => ?_) ha
  have h_loc_102 := (projection_eq_of_bracket_eq_zero A).1 hA
  rw [show (exists_derivation_over_algebraic_extension γ₀.1)⁻¹ = exists_derivation_over_algebraic_extension γ₀⁻¹.1 from integral_matrix_inv ℚ γ₀] at h_loc_102
  rw [Submodule.mem_comap, ← complexification_integral_matrix, ← complexification_integral_matrix, ← complexification_preserves_subspace_action]
  exact complexification_mem_span h_loc_102

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
