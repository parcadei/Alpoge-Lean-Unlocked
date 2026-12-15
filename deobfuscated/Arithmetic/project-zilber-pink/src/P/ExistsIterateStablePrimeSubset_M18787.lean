import P.TrdegOfIndependentCoordinatePolynomial_M96930
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data HasComplexityBound ArithmeticHypotheses SplitLieQuotient Inv_100 GeneratedSublattice Eqv conjugate_germ_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.G

def symplectic_comparison_of_auxiliary_bounds (T : WittCoordinateLift (g + r)) : is_admissible_matrix.is_projective_tensor_power g r ℂ := fromRows (adjoint_conjugate_bracket_coordinates T) 0
def constraint_indicator_product (P : Fin r → Fin r → upper_half_plane_relation g ℂ) (b : is_admissible_matrix.is_projective_tensor_power g r ℂ) (T : WittCoordinateLift (g + r)) : Matrix (Fin g) (Fin r) ℂ :=
  derivation_to_triples (local_component_lifting T) * (symplectic_comparison_of_auxiliary_bounds T - b - exists_ball_eventually_regular P (symplectic_comparison_of_auxiliary_bounds T - b))
def joint_observable_filtration (P : Fin r → Fin r → upper_half_plane_relation g ℂ) (b : is_admissible_matrix.is_projective_tensor_power g r ℂ) (c : IteratedIdealBounds r ℂ) (T : WittCoordinateLift (g + r)) : IteratedIdealBounds r ℂ :=
  T.submatrix (Fin.natAdd g) (Fin.natAdd g) - c + (2 : ℂ)⁻¹ • bilinear_operation_bound (symplectic_comparison_of_auxiliary_bounds T - b) (exists_ball_eventually_regular P (symplectic_comparison_of_auxiliary_bounds T - b) + b)

theorem phase_coordinates_eq (τ : WittCoordinateLift g) (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) : adjoint_conjugate_bracket_coordinates (field_range_le_of_ratios_generate τ v s) = derivation_to_triples τ * exists_nonzero_twisted_power_sum v := by
  ext i j
  simp [adjoint_conjugate_bracket_coordinates, field_range_le_of_ratios_generate]
theorem lift_eq_from_rows (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) : exists_nonzero_twisted_power_sum v = fromRows (exists_nonzero_twisted_power_sum v.toRows₁) (exists_nonzero_twisted_power_sum v.toRows₂) := by ext (i | i) j <;> rfl
theorem period_derivation_eq_transpose_mul_symplectic {τ : WittCoordinateLift g} (h : τ.IsSymm) : derivation_to_triples τ = (stacked_period_matrix τ)ᵀ * J (Fin g) ℂ := by
  rw [stacked_period_matrix, transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, h.eq, derivation_to_triples]
  simp
theorem period_product_eq_zero_of_commute (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {x : upper_half_plane_relation g ℝ} (hx : complex_of_rooted_direction_system τ * x = x * complex_of_rooted_direction_system τ) :
    derivation_to_triples τ * exists_nonzero_twisted_power_sum x * stacked_period_matrix τ = 0 := by
  obtain ⟨-, h2, -, -, h5⟩ := (l1 g).1 τ h
  have e1 : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ := (h5 _).2 rfl
  have e2 : (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ))ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ)) := by
    have := congrArg exists_nonzero_twisted_power_sum h2
    rw [adjoint_vanishing_relation, real_matrix_map_mul, real_matrix_map_mul, show exists_nonzero_twisted_power_sum (J (Fin g) ℝ) = J (Fin g) ℂ from map_symplectic_matrix_1 ofRealHom,
      show exists_nonzero_twisted_power_sum (0 : upper_half_plane_relation g ℝ) = 0 by ext; simp [exists_nonzero_twisted_power_sum]] at this
    exact eq_neg_of_add_eq_zero_left this
  have spe_100 : derivation_to_triples τ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) = -(I • derivation_to_triples τ) := by
    rw [period_derivation_eq_transpose_mul_symplectic h.1, ← Matrix.smul_mul, ← transpose_smul, ← e1, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      Matrix.mul_neg, neg_neg]
  have finite_prime_condition_of_max_valuation_diff := congrArg (fun y => derivation_to_triples τ * exists_nonzero_twisted_power_sum y * stacked_period_matrix τ) hx
  simp only [real_matrix_map_mul] at finite_prime_condition_of_max_valuation_diff
  rw [← Matrix.mul_assoc, spe_100, ← Matrix.mul_assoc, Matrix.mul_assoc _ (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ)), e1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at finite_prime_condition_of_max_valuation_diff
  exact (smul_eq_zero.1 finite_prime_condition_of_max_valuation_diff).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem exists_iterate_stable_prime_subset (l1 : coefficientNorm_1) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (P : Fin r → Fin r → upper_half_plane_relation g ℚ)
    (hP : ∀ j k, complex_of_rooted_direction_system (local_component_lifting T) * exists_positive_trace_ratio (P j k) = exists_positive_trace_ratio (P j k) * complex_of_rooted_direction_system (local_component_lifting T)) (b : is_admissible_matrix.is_projective_tensor_power g r ℂ) (c : IteratedIdealBounds r ℂ) :
    constraint_indicator_product (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) b T = derivation_to_triples (local_component_lifting T) * (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b - tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b)) ∧
    (tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b) = exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b → ∃ f, joint_observable_filtration (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) b c T =
      is_semisimple_ad_of_commuting T - (c + (2 : ℂ)⁻¹ • tensor_power_pairing ℂ b (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))) -
        (2 : ℂ)⁻¹ • tensor_power_pairing ℂ (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b) (tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) f)) := by
  have hτ : local_component_lifting T ∈ exi_130 g := hT.2
  have hz : adjoint_conjugate_bracket_coordinates T = derivation_to_triples (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) := by
    conv_lhs => rw [← ((ad_cube_apply_eq_ad_apply g r).1 T hT).1]
    exact phase_coordinates_eq _ _ _
  have h1 : symplectic_comparison_of_auxiliary_bounds T = exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂ := by
    rw [symplectic_comparison_of_auxiliary_bounds, hz, derivation_to_triples, stacked_period_matrix, fromRows_mul]
    conv_lhs => rw [lift_eq_from_rows, fromCols_mul_fromRows]
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_apply, ← sub_eq_add_neg]; rfl
    · simp only [fromRows_apply_inr, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply]; exact (sub_self _).symm
  have h2 : derivation_to_triples (local_component_lifting T) * (stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂) = 0 := by
    rw [← Matrix.mul_assoc, derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]
    simp
  have h3 : derivation_to_triples (local_component_lifting T) * tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂) = 0 := by
    change derivation_to_triples (local_component_lifting T) * exists_ball_eventually_regular _ _ = 0
    simp only [exists_ball_eventually_regular, Matrix.mul_sum, ← Matrix.mul_assoc, ← complexify_rational_matrix, period_product_eq_zero_of_commute l1 hτ (hP _ _), Matrix.zero_mul,
      Finset.sum_const_zero]
  have h4 : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = is_semisimple_ad_of_commuting T - (2 : ℂ)⁻¹ • tensor_power_pairing ℂ (symplectic_comparison_of_auxiliary_bounds T) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) := by
    rw [← block_sum_eq_reindex_1, bilinear_operation_bound, symplectic_comparison_of_auxiliary_bounds, lift_eq_from_rows, transpose_mul_symplectic_from_rows, transpose_mul_symplectic_from_rows, is_semisimple_ad_of_commuting]
    simp
  have h5 : tensor_power_pairing ℂ (stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂)
      (tensor_power_map (fun j k => intermediate_field_of_polynomial_hypotheses (P j k)) (stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂)) = 0 :=
    pairing_eq_zero_of_orthogonal (by rw [transpose_mul, Matrix.mul_assoc _ (stacked_period_matrix _)ᵀ, ← period_derivation_eq_transpose_mul_symplectic hτ.1, Matrix.mul_assoc, h3, Matrix.mul_zero])
  have abv_100 : symplectic_comparison_of_auxiliary_bounds T - b = exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b - stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂ := by rw [h1]; abel
  refine ⟨?_, fun h => ⟨stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂, ?_⟩⟩
  · change derivation_to_triples _ * (_ - tensor_power_map _ _) = _
    rw [abv_100, map_sub _ (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b)]
    simp only [Matrix.mul_sub, h2, h3, sub_zero]
  · change _ - c + _ • tensor_power_pairing ℂ _ (tensor_power_map _ _ + b) = _
    rw [h4, abv_100, map_sub (tensor_power_map _) (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - b), h, h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, bilinear_self_eq_zero, h5]
    module

theorem normalized_inverse_of_cone (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (x : is_admissible_matrix.is_projective_tensor_power g r ℝ) {X η : ℝ} (hX : 2 ≤ X) (hg : (g : ℝ) ≤ X)
    (hη : 0 ≤ η) (hc : has_normalized_inverse_data X (complex_of_rooted_direction_system τ)) (hz : has_normalized_inverse_data η (derivation_to_triples τ * exists_nonzero_twisted_power_sum x)) : has_normalized_inverse_data (X ^ 3 * η) (exists_nonzero_twisted_power_sum x) := by
  obtain ⟨-, h1, h2, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 τ h x 0 isSymm_zero
  rw [elliptic_quotient_parameter, h1, phase_coordinates_eq, ← Matrix.mul_assoc] at h2
  have a1 : has_normalized_inverse_data η ((derivation_to_triples τ * exists_nonzero_twisted_power_sum x).map re) := fun i j => (abs_re_le_norm _).trans (hz i j)
  have a2 : has_normalized_inverse_data η ((derivation_to_triples τ * exists_nonzero_twisted_power_sum x).map im) := fun i j => (abs_im_le_norm _).trans (hz i j)
  have a3 : Fintype.card (Fin g) * (X * η) ≤ X * (X * η) :=
    mul_le_mul_of_nonneg_right (by simpa using hg) (by positivity)
  have le_one_sub_inv_mul : η + X * (X * η) ≤ X ^ 3 * η := by
    have : 1 + X * X ≤ X ^ 3 := by nlinarith
    nlinarith
  refine normalized_inverse_data_of_real_iff.2 ?_
  rw [← h2]
  rintro (i | i) j
  · exact (normalized_inverse_sub a1 (normalized_inverse_data_mul_2 (x := τ.map re * (τ.map im)⁻¹) (fun a b => hc (.inl a) (.inl b)) a2) i j).trans
      (by linarith)
  · exact (normalized_inverse_neg (normalized_inverse_data_mul_2 (x := (τ.map im)⁻¹) (fun a b => hc (.inr a) (.inl b)) a2) i j).trans (by linarith)

theorem tensor_constraint_bound {X : ℝ} (hX : 2 ≤ X) (hg : (Fintype.card (power_series_order_ideal g) : ℝ) ≤ X) (hr : (Fintype.card (Fin r) : ℝ) ≤ X)
    {P : Fin r → Fin r → upper_half_plane_relation g ℂ} {b : is_admissible_matrix.is_projective_tensor_power g r ℂ} {c : IteratedIdealBounds r ℂ} {T : WittCoordinateLift (g + r)} (hP : ∀ j k, has_normalized_inverse_data (X ^ 1) (P j k))
    (hb : has_normalized_inverse_data (X ^ 1) b) (hc : has_normalized_inverse_data (X ^ 1) c) (hT : has_normalized_inverse_data (X ^ 1) T) : has_normalized_inverse_data (X ^ 10) (constraint_indicator_product P b T) ∧ has_normalized_inverse_data (X ^ 14) (joint_observable_filtration P b c T) := by
  have h0 : (1 : ℝ) ≤ X ^ 1 := by linarith [pow_one X]
  have hz : has_normalized_inverse_data (X ^ 1) (symplectic_comparison_of_auxiliary_bounds T) := by
    rintro (i | i) j
    · exact hT _ _
    · exact norm_zero.le.trans (by linarith)
  have hy : has_normalized_inverse_data (X ^ 2) (symplectic_comparison_of_auxiliary_bounds T - b) := normalized_inverse_mono (normalized_inverse_sub hz hb) (double_pow_le_succ hX 1)
  have hs : ∀ j k : Fin r, has_normalized_inverse_data (X ^ 0) (single k j (1 : ℂ)) := fun j k a b => by
    simp only [single, Matrix.of_apply]
    split_ifs <;> simp
  have ha : has_normalized_inverse_data (X ^ 7) (exists_ball_eventually_regular P (symplectic_comparison_of_auxiliary_bounds T - b)) :=
    normalized_inverse_sum hX hr fun j => normalized_inverse_sum hX hr fun k => normalized_inverse_data_mul hX hr (normalized_inverse_data_mul hX hg (hP j k) hy) (hs j k)
  have ho : has_normalized_inverse_data (X ^ 1) (derivation_to_triples (local_component_lifting T)) := by
    rintro i (j | j)
    · exact (bounded_one i j).trans h0
    · exact (norm_neg _).le.trans (hT _ _)
  have blo_104 : has_normalized_inverse_data (X ^ 0) (J (Fin g) ℂ) := by
    rw [pow_zero]
    rintro (i | i) (j | j)
    · exact norm_zero.le.trans zero_le_one
    · exact normalized_inverse_neg bounded_one i j
    · exact bounded_one i j
    · exact norm_zero.le.trans zero_le_one
  have hq : has_normalized_inverse_data (X ^ 8) (exists_ball_eventually_regular P (symplectic_comparison_of_auxiliary_bounds T - b) + b) := normalized_inverse_mono (normalized_inverse_add ha (normalized_inverse_pow_mono hX hb (by norm_num))) (double_pow_le_succ hX 7)
  have hk : has_normalized_inverse_data (X ^ 13) (bilinear_operation_bound (symplectic_comparison_of_auxiliary_bounds T - b) (exists_ball_eventually_regular P (symplectic_comparison_of_auxiliary_bounds T - b) + b)) :=
    normalized_inverse_mono (normalized_inverse_sub (normalized_inverse_data_mul hX hg (normalized_inverse_data_mul hX hg (normalized_inverse_transpose hq) blo_104) hy) (normalized_inverse_data_mul hX hg (normalized_inverse_data_mul hX hg (normalized_inverse_transpose hy) blo_104) hq))
      (double_pow_le_succ hX 12)
  refine ⟨normalized_inverse_data_mul hX hg ho (normalized_inverse_mono (normalized_inverse_sub (normalized_inverse_pow_mono hX hy (by norm_num)) ha) (double_pow_le_succ hX 7)),
    normalized_inverse_mono (normalized_inverse_add (normalized_inverse_pow_mono hX (normalized_inverse_mono (normalized_inverse_sub (fun i j => hT _ _) hc) (double_pow_le_succ hX 1)) (by norm_num))
      fun i j => le_trans ?_ (hk i j)) (double_pow_le_succ hX 13)⟩
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem matrix_regularity_joint_observables (P : Fin r → Fin r → upper_half_plane_relation g ℂ) (b : is_admissible_matrix.is_projective_tensor_power g r ℂ) (c : IteratedIdealBounds r ℂ) : matrix_regularity (constraint_indicator_product P b) ∧ matrix_regularity (joint_observable_filtration P b c) := by
  have hz : matrix_regularity (symplectic_comparison_of_auxiliary_bounds : WittCoordinateLift (g + r) → _) := by
    rintro (i | i) j
    · exact fun _ h => h _ _
    · exact fun _ _ => differentiable_const _
  have hy := hz.fg_adjoin_and_is_transcendence_basis (matrix_regularity.const b)
  have ha : matrix_regularity fun T : WittCoordinateLift (g + r) => exists_ball_eventually_regular P (symplectic_comparison_of_auxiliary_bounds T - b) :=
    matrix_regularity.pol_100 fun j => matrix_regularity.pol_100 fun k => ((matrix_regularity.const (P j k)).mul hy).mul (matrix_regularity.const _)
  have ho : matrix_regularity fun T : WittCoordinateLift (g + r) => derivation_to_triples (local_component_lifting T) := by
    rintro i (j | j)
    · exact fun _ _ => differentiable_const _
    · exact fun _ h => (h _ _).neg
  have hq := ha.add (matrix_regularity.const b)
  exact ⟨ho.mul (hy.fg_adjoin_and_is_transcendence_basis ha), ((matrix_regularity.sub' _ _).fg_adjoin_and_is_transcendence_basis (matrix_regularity.const c)).add
    ((((hq.trdeg_of_independent_coordinate_polynomials.mul (matrix_regularity.const _)).mul hy).fg_adjoin_and_is_transcendence_basis ((hy.trdeg_of_independent_coordinate_polynomials.mul (matrix_regularity.const _)).mul hq)).smul _)⟩

theorem valuation_bound_of_canonical_data (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) : matrix_differentiability_condition := by
  intro g r b c 𝔥 B L 𝔮 hc ht hj T hT
  obtain ⟨e0, hs, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  have hα : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 b c) := (((dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have hs' : (is_semisimple_ad_of_commuting T - exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (elliptic_quotient_parameter T))).IsSymm := by
    refine hs.sub (IsSymm.map ((hc.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, bilinear_operation_bound, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T - exists_positive_trace_ratio b) _ hs'
  have e1 := iterate_two_pow_le_ack 1 (one_mem _) b c hc
  have t1 : toR (1 : upper_half_plane_relation g ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  rw [((exists_square_decomposition_of_quartic g).2.2.1 _).1, t1, Matrix.one_mul, sub_add_cancel, block_sum_eq_reindex_1 _ (elliptic_quotient_parameter T - exists_positive_trace_ratio b), map_sub, bilinear_self_eq_zero, sub_zero, ← block_sum_eq_reindex_1,
    sub_add_cancel, e0] at e1
  have e2 := (((analytic_compatibility g r _ a1).2.1 𝔥 B L ht).1)
  rw [a2, a3, le_one_sub_inv_mul] at e2
  rw [← e2]
  have hu : IsUnit (rel_index_bound_and_finite_cover 1 b c).det := SymplecticGroup.symplectic_det hα.1
  constructor
  · intro h
    have hi := (linear_independence_eq g r _ hα).1
    have := (((linear_independence_eq g r _ hi).2.2.2 𝔮 (mk true 𝔥 B L) fun A => by
      rw [hj, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T hT).2.1 h
    rw [← congrArg (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c)⁻¹) e1, ← ((number_field_polynomial_data_2 g r _ a1).2.2.2 _ hα).2.2 _ hi, nonsing_inv_mul _ hu,
      ((exists_square_decomposition_of_quartic (g + r)).2.2.1 _).1] at this
    exact this
  · intro h
    have := (((linear_independence_eq g r _ hα).2.2.2 _ _ hj).2.2 _ a1).2.1 h
    rwa [e1] at this

end is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3
