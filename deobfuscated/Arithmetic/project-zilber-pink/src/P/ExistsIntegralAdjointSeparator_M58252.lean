import P.MatrixBoundsOfEntrywiseApprox_M46554
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} (K : Type) [Field K] [CharZero K]
omit [CharZero K] in
theorem extend_matrix_subspace_mono {A B : Submodule ℚ (Matrix m n ℚ)} (h : A ≤ B) : extend_matrix_subspace K A ≤ extend_matrix_subspace K B := Submodule.span_mono (Set.image_mono h)
theorem extend_subspace_le_sup {U A B : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ A ⊔ B) : extend_matrix_subspace K U ≤ extend_matrix_subspace K A ⊔ extend_matrix_subspace K B :=
  extend_matrix_subspace_le K (s := A ∪ B) (by rwa [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]) _ fun x hx => hx.elim
    (fun h => Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩))
    fun h => Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
omit [CharZero K] in
theorem symmetric_of_mem_extended_subspace {L : Submodule ℚ (Matrix n n ℚ)} (h : ∀ S ∈ L, S.IsSymm) : ∀ Y ∈ extend_matrix_subspace K L, Y.IsSymm :=
  extend_subspace_map_eq_span (LinearMap.eqLocus (transposeLinearEquiv n n K K).toLinearMap LinearMap.id) LinearMap.id
    fun S hS => (h S hS).map _
end
theorem symmetric_matrix_block_decomposition (v : is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) : IsNilpotent (bounded_aeval_of_common_denominator 0 0 v S) :=
  IsNilpotent.map (r := fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
    (fromBlocks (-(0 : ℚ) • 1) S 0 ((0 : ℚ) • 1))) ⟨3, by
      simp [pow_succ, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols,
        fromBlocks_mul_fromRows]⟩ (reindexAlgEquiv ℚ ℚ (spe_100 g r))
theorem dyadic_valuation_bound_eq_zero (l1 : coefficientNorm_1) {𝔩 : Lie g} {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (h : ∀ A ∈ 𝔩, complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ) :
    SiegelGeometry.dyadic_quadratic_valuation_bound 𝔩 τ = 0 := by
  have : derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ = ⊥ := eq_bot_iff.2 fun Y hY => by
    have h1 : complex_of_rooted_direction_system τ * Y = Y * complex_of_rooted_direction_system τ := extend_subspace_map_eq_span (U := 𝔩.toSubmodule)
      (LinearMap.eqLocus (LinearMap.mulLeft ℝ (complex_of_rooted_direction_system τ)) (LinearMap.mulRight ℝ (complex_of_rooted_direction_system τ))) LinearMap.id h Y hY.1
    have h2 : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := hY.2
    rw [← h1, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
    have h3 := congrArg (complex_of_rooted_direction_system τ * ·) h2
    simpa only [← Matrix.mul_assoc, ((l1 g).1 τ hτ).1, neg_one_mul, mul_zero, neg_eq_zero, Submodule.mem_bot] using h3
  rw [SiegelGeometry.dyadic_quadratic_valuation_bound, this, finrank_bot]
def exists_integral_adjoint_separator (g r : ℕ) (R : Type) [Field R] : LinearMap.BilinForm R (is_projective_tensor_power g r R) :=
  LinearMap.mk₂ R (fun x y => (xᵀ * (J (Fin g) R * y)).trace) (fun _ _ _ => by simp [Matrix.add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) fun _ _ _ => by simp
theorem adjoint_separator_skew {R : Type} [Field R] (x y : is_projective_tensor_power g r R) : exists_integral_adjoint_separator g r R x y = -exists_integral_adjoint_separator g r R y x := by
  simp only [exists_integral_adjoint_separator, LinearMap.mk₂_apply]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
theorem pairing_mul_skew_1 {R : Type} [Field R] {a : upper_half_plane_relation g R} (h : PlaceSpecialization a) (x y : is_projective_tensor_power g r R) :
    exists_integral_adjoint_separator g r R x (a * y) = -exists_integral_adjoint_separator g r R (a * x) y := by
  simp only [exists_integral_adjoint_separator, LinearMap.mk₂_apply]
  rw [← Matrix.mul_assoc (J _ _), eq_neg_of_add_eq_zero_right h, transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
theorem is_compl_orthogonal (l1 : coefficientNorm_1) {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g)
    (h : ∀ b ∈ B, complex_of_rooted_direction_system τ * exists_positive_trace_ratio b ∈ extend_matrix_subspace ℝ B) : IsCompl B ((exists_integral_adjoint_separator g r ℚ).orthogonal B) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => by rw [adjoint_separator_skew, h, neg_zero]).2
    (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have h1 : exists_integral_adjoint_separator g r ℝ (exists_positive_trace_ratio x) (complex_of_rooted_direction_system τ * exists_positive_trace_ratio x) = 0 := extend_subspace_map_eq_span ⊥ (exists_integral_adjoint_separator g r ℝ (exists_positive_trace_ratio x)) (fun y hy => by
    have h2 : exists_integral_adjoint_separator g r ℚ x y = 0 := by rw [adjoint_separator_skew, show exists_integral_adjoint_separator g r ℚ y x = 0 from hx' y hy, neg_zero]
    have h3 := (AddMonoidHom.map_trace (Rat.castHom ℝ) (xᵀ * (J (Fin g) ℚ * y))).symm.trans
      ((congrArg (Rat.castHom ℝ) h2).trans (map_zero _))
    rw [Matrix.map_mul, Matrix.map_mul, ← map_symplectic_matrix_2 ℚ, show (rational_box_approximation_of_definable_1 ℚ (J (Fin g) ℤ)).map (Rat.castHom ℝ) = _ from map_rational_box ℝ _,
      map_symplectic_matrix_2] at h3
    exact h3) _ (h x hx)
  have hp := ((l1 g).1 τ hτ).2.2.1
  have h2 : ∑ j, ((exists_positive_trace_ratio x)ᵀ * (finite_type_of_open_fiber_point τ * exists_positive_trace_ratio x)) j j = 0 := by
    show ((exists_positive_trace_ratio x)ᵀ * (finite_type_of_open_fiber_point τ * exists_positive_trace_ratio x)).trace = 0
    rw [finite_type_of_open_fiber_point, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc, neg_eq_zero]
    exact h1
  ext i j
  by_contra eva_108
  exact (hp.dotProduct_mulVec_pos (x := (exists_positive_trace_ratio x)ᵀ j) fun e => eva_108 (Rat.cast_eq_zero.1 (congrFun e i))).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg ((exists_positive_trace_ratio x)ᵀ j)).1 h2 j
      (Finset.mem_univ j))

theorem small_range_lie_condition (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (t0 : adjoint_relation_of_local_coordinates) (m1 : block_coordinate_linearity_and_recovery) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (core_condition_22 : analytic_continuity_condition_1) (analytic_compatibility : analytic_continuation_condition_5) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) {𝔮 𝔟 : Lie (g + r)}
    {𝔲 : Sub r} {T : WittCoordinateLift (g + r)} (hA : SmallRangeSequence 𝔮 T) (hw : quotient_curve_label g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer) (h3 : bounded_doubled_coordinates g 𝔲 ≤ 𝔟) :
    ∃ h_arg_4013 admissible_subobject, 𝔲 ≤ admissible_subobject ∧ LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject ∧ ((∀ x ∈ analytic_composition_bound 𝔮, ∀ y ∈ analytic_composition_bound 𝔮, bilinear_operation_bound x y ∈ 𝔲) → admissible_subobject = 𝔲) := by
  have exists_coordinate_slice_degree_lt_three := hA.2.1
  have pb : ∀ A ∈ 𝔟, rational_block_condition A := fun A h => exists_coordinate_slice_degree_lt_three A (h1 h)
  obtain ⟨exists_uniform_fixed_space_bounds, -, eq, -⟩ := (analytic_compatibility g r T hA.1).2.2.1 𝔮 exists_coordinate_slice_degree_lt_three (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, SmallRangeSequence 𝔮 T → lie_subspace_compatible 𝔟 T := fun T h =>
    (((core_condition_22 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((core_condition_22 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, SmallRangeSequence 𝔮 T → (SiegelGeometry.lie_subspace_compatible (ad_sq_sub_two_i_smul_ad_eq_zero 𝔟) (local_component_lifting T) ∧ ∀ b ∈ analytic_composition_bound 𝔟, complex_of_rooted_direction_system (local_component_lifting T) * exists_positive_trace_ratio b ∈ extend_matrix_subspace ℝ (analytic_composition_bound 𝔟)) ∧ _ := fun T h =>
    have a := (analytic_compatibility g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((analytic_compatibility g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := is_compl_orthogonal l1 hA.1.2 (gb T hA).1.2
  have mem_102 : ad_sq_sub_two_i_smul_ad_eq_zero 𝔟 ≤ ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 := fun _ h => (lie_membership_iff m1 exists_coordinate_slice_degree_lt_three).2 (h1 ((lie_membership_iff m1 pb).1 h))
  have diagonal_exponent_le_add_one : analytic_composition_bound 𝔟 ≤ analytic_composition_bound 𝔮 := fun _ h => (mem_coordinate_subspace_iff m1).2 (h1 ((mem_coordinate_subspace_iff m1).1 h))
  have term_le_of_neg_translate : ana_101 𝔟 ≤ ana_101 𝔮 := fun _ h => (mem_iff_zero_block_mem m1).2 (h1 ((mem_iff_zero_block_mem m1).1 h))
  have h_le_3130 : 𝔲 ≤ ana_101 𝔟 := fun S h => (mem_iff_zero_block_mem m1).2 (h3 (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩))
  obtain ⟨L, L1, L2, period_coordinate_list, exponential_coordinate_list, lie_trace_nondegeneracy⟩ : ∃ L : Sub r, 𝔲 ≤ L ∧ L ≤ ana_101 𝔮 ∧ ana_101 𝔮 ≤ L ⊔ ana_101 𝔟 ∧ (∀ x ∈ analytic_composition_bound 𝔮, ∀ y ∈ analytic_composition_bound 𝔮, bilinear_operation_bound x y ∈ L) ∧
      ((∀ x ∈ analytic_composition_bound 𝔮, ∀ y ∈ analytic_composition_bound 𝔮, bilinear_operation_bound x y ∈ 𝔲) → L ⊓ ana_101 𝔟 = 𝔲) := by
    by_cases hP : ∀ x ∈ analytic_composition_bound 𝔮, ∀ y ∈ analytic_composition_bound 𝔮, bilinear_operation_bound x y ∈ 𝔲
    · obtain ⟨L, a1, a2⟩ := IsModularLattice.exists_inf_eq_and_sup_eq h_le_3130 term_le_of_neg_translate
      have a3 : 𝔲 ≤ L := a1.ge.trans inf_le_right
      exact ⟨L, a3, le_sup_right.trans a2.le, a2.ge.trans (sup_comm _ _).le, fun x hx y hy => a3 (hP x hx y hy),
        fun _ => (inf_comm _ _).trans a1⟩
    · exact ⟨_, h_le_3130.trans term_le_of_neg_translate, le_rfl, le_sup_left, exists_uniform_fixed_space_bounds.2.2.2, fun h => absurd h hP⟩
  obtain ⟨t, -, ht⟩ := t0 g (ad_sq_sub_two_i_smul_ad_eq_zero 𝔟)
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (exists_affine_fourth_power_repr g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have tr : IndicatorDecomposition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L := ⟨fun a h => exists_uniform_fixed_space_bounds.1 a h.1, fun S h => exists_uniform_fixed_space_bounds.2.1 S (L2 h),
    fun a ha v wed_100 => ⟨exists_uniform_fixed_space_bounds.2.2.1 a ha.1 v wed_100.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((lie_membership_iff m1 exists_coordinate_slice_degree_lt_three).1 ha.1)) _ ((mem_coordinate_subspace_iff m1).1 hx)
      rw [block_matrix_commutator _ _ _ _ _ _ m1 (exists_uniform_fixed_space_bounds.1 a ha.1) zero_family_of_tendsto_at_top] at h4
      have h5 := (eventually_filtration_succ_eq m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (pairing_mul_skew_1 (exists_uniform_fixed_space_bounds.1 a ha.1) x v).trans (neg_eq_zero.2 (wed_100.2 _ h5))⟩, fun x hx y hy => exponential_coordinate_list x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, wed_100, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ exists_uniform_fixed_space_bounds).1 A).2 ⟨c, hc, a, ha.1, v, wed_100.1, S, L2 hS, e⟩)
  have hw' := curve_label_mem_normalizer m1 tr true
  have eventually_det_norm_controls_sum := fun T h => ((analytic_compatibility g r T h).2.1 _ _ _ tr).1.2
  clear hm
  generalize mk true (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L = h_arg_4013 at *
  refine ⟨h_arg_4013, L ⊓ ana_101 𝔟, le_inf L1 h_le_3130, ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩, lie_trace_nondegeneracy⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(mem_iff_zero_block_mem m1).1 (e2.ge hS.1), (mem_iff_zero_block_mem m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((analytic_compatibility g r T h.1).2.1 _ _ _ exists_uniform_fixed_space_bounds).1.1 (eq ▸ h :)
  obtain ⟨τ', evr_100, blm_100, def_100⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (extend_subspace_le_sup ℝ (A := analytic_composition_bound 𝔟) (B := analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ diagonal_exponent_le_add_one, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, eval_sum_smul_basis⟩ := Submodule.mem_sup.1 (extend_subspace_le_sup ℂ period_coordinate_list a2)
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 τ' evr_100.1 v' s' (symmetric_of_mem_extended_subspace ℂ tr.2.1 _ hs')
  have d1 : SmallRangeSequence h_arg_4013 (field_range_le_of_ratios_generate τ' v' s') := eventually_det_norm_controls_sum _ c1 (by
    rw [c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation]
    refine ⟨⟨evr_100.1, tr.1, ?_⟩, hv', hs'⟩
    have := (exists_affine_fourth_power_repr g).1 {ad_sq_sub_two_i_smul_ad_eq_zero 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (complex_of_rooted_direction_system τ') (complex_of_rooted_direction_system (local_component_lifting T)) ▸ (derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮)).add_mem (extend_matrix_subspace_mono ℝ (A := (ad_sq_sub_two_i_smul_ad_eq_zero 𝔟).toSubmodule) mem_102 evr_100.2)
      a0.2.2, (determinant_product_equations_of_fintype _).2 blm_100⟩)
  have d2 : field_range_le_of_ratios_generate τ' v' s' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ evr_100, ?_, ?_⟩
    · rw [curve_point_vanishing_of_fiber_hypotheses, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [integer_ring_criterion_of_saturation, ← eval_sum_smul_basis, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((algebra_identity_eq_1 g r _ _ (((core_condition_22 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((algebra_identity_eq_1 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have analytic_complexity_bound := (((analytic_compatibility g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(h_arg_4013.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : analytic_composition_bound (h_arg_4013 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v wed_100 => cp.disjoint.le_bot
    ⟨(mem_coordinate_subspace_iff m1).2 ((mem_coordinate_subspace_iff m1).1 wed_100).2, (e1.le ((mem_coordinate_subspace_iff m1).2 ((mem_coordinate_subspace_iff m1).1 wed_100).1)).2⟩
  have f2 : ana_101 (h_arg_4013 ⊓ 𝔟) = L ⊓ ana_101 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, mem_iff_zero_block_mem m1, mem_iff_zero_block_mem m1, mem_iff_zero_block_mem m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, dyadic_valuation_bound_eq_zero l1 evr_100.1 fun A hA => by
    have := (lie_membership_iff m1 d3.2.1).1 hA
    exact def_100 A ((lie_membership_iff m1 pb).2 this.2) ((map_zeta_ratio_inv_action A).1 (e0.le ((lie_membership_iff m1 d1.2.1).2 this.1)).2)] at analytic_complexity_bound
  exact ⟨_, d2, d1, by omega⟩

theorem height_estimate_of_quartic_duplication (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (t0 : adjoint_relation_of_local_coordinates) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11)
    (analytic_compatibility : analytic_continuation_condition_5) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) : SL := by
  intro g r 𝔮 𝔟 𝔲 T hA h1 h2 h3
  obtain ⟨⟨v₀, s₀, hs, hw⟩, -⟩ := analytic_compatibility g r T hA.1
  have exists_coordinate_slice_degree_lt_three := group_condition_of_symmetric dot_product_singleton_words (one_mem _) v₀ hs
  have hu := is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three
  obtain ⟨pq', eventually_one_le_weighted_norm_sq, -, abv_100⟩ := linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three
  obtain ⟨h_arg_10996, cartier_operator_of_perfect_field⟩ := exists_local_matrix_data_1 hu 𝔮
  obtain ⟨h_arg_2636, valuation_det_le_of_span⟩ := exists_local_matrix_data_1 hu 𝔟
  have A1 := ((abv_100 _ _ cartier_operator_of_perfect_field).2.2 T hA.1).2.1 hA
  obtain ⟨h_arg_1948, admissible_subobject, shifted_commutator_sandwich_eq_zero, ⟨⟨-, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, scaled_product_le_scaled_sq⟩, connected_invariant_open_comparison⟩ := small_range_lie_condition l1 exists_affine_fourth_power_repr t0 m1 ad_cube_apply_eq_ad_apply core_condition_22 analytic_compatibility algebra_identity_eq_1 A1
    (((core_condition_22 g r).2.2 _ A1.1).2.1 _ A1.2.2 hw) ((lie_inclusion_iff hu valuation_det_le_of_span cartier_operator_of_perfect_field).1 h1) ((lie_inclusion_iff hu cartier_operator_of_perfect_field (normalizer_inter_integral_realization hu valuation_det_le_of_span)).1 h2)
    ((lie_inclusion_iff hu (eventually_one_le_weighted_norm_sq 𝔲) valuation_det_le_of_span).1 h3)
  obtain ⟨𝔨, arithmetic_analytic_parametrization_base_change⟩ := exists_rational_local_matrix_data hu h_arg_1948
  have ci : RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 v₀ s₀) (𝔨 ⊓ 𝔟) (h_arg_1948 ⊓ h_arg_2636) := fun A => and_congr (arithmetic_analytic_parametrization_base_change A) (valuation_det_le_of_span A)
  refine ⟨𝔨, admissible_subobject, shifted_commutator_sandwich_eq_zero, ⟨⟨h1, h2, (lie_inclusion_iff hu arithmetic_analytic_parametrization_base_change cartier_operator_of_perfect_field).2 mul_106, (lie_inclusion_iff hu (eventually_one_le_weighted_norm_sq admissible_subobject) ci).2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, fun T h => ?_⟩,
    fun hP => connected_invariant_open_comparison fun x hx y hy => ?_⟩
  · obtain ⟨X, a1, a2, a3⟩ := scaled_product_le_scaled_sq _ (((abv_100 _ _ cartier_operator_of_perfect_field).2.2 T h.1).2.1 h)
    rw [← ((abv_100 _ _ valuation_det_le_of_span).2.2 T h.1).2.2.1] at a1
    obtain ⟨T', a1, rfl⟩ := a1
    have le_one_sub_inv_mul := (((linear_independence_eq g r _ pq').2.2.2 _ _ (rational_and_local_matrix_data_symm hu arithmetic_analytic_parametrization_base_change)).2.2 _ a2.1).2.1 a2
    have iterate_two_pow_le_ack := upper_half_plane_action_inv_cancel exists_square_decomposition_of_quartic number_field_polynomial_data_2 linear_independence_eq pq' a1.1
    rw [nonsing_inv_nonsing_inv _ hu] at iterate_two_pow_le_ack
    exact ⟨T', a1, iterate_two_pow_le_ack ▸ le_one_sub_inv_mul, ((abv_100 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩
  · have map_polynomial_family_comp : ∀ x ∈ analytic_composition_bound h_arg_10996, ∃ S, bounded_aeval_of_common_denominator 0 0 x S ∈ 𝔮 := fun x hx => by
      obtain ⟨v', S', evr_100, -, blm_100⟩ := adjoin_generator_comparison m1 dot_product_singleton_words (one_mem _) v₀ hs hA.2.1 cartier_operator_of_perfect_field ((mem_coordinate_subspace_iff m1).1 hx)
      rw [(blm_100 rfl rfl).1, Matrix.mul_zero, Matrix.zero_mul, inv_one, Matrix.one_mul] at evr_100
      exact ⟨S', evr_100⟩
    obtain ⟨S, hS⟩ := map_polynomial_family_comp x hx
    obtain ⟨S', hS'⟩ := map_polynomial_family_comp y hy
    obtain ⟨Z, int_109, e⟩ := ((m1 g r).2.2.1 𝔲 _).1 (hP _ hS _ hS' (symmetric_matrix_block_decomposition _ _) (symmetric_matrix_block_decomposition _ _)
      ((m1 g r).1 ℚ 0 0 0 0 0 x x S S).2.2.1 ((m1 g r).1 ℚ 0 0 0 0 0 y y S' S').2.2.1)
    have := ((parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ m1).1 ((block_matrix_commutator 0 0 x y S S' m1 zero_family_of_tendsto_at_top zero_family_of_tendsto_at_top).symm.trans e)).2.2.2
    simp only [mul_zero, zero_smul, add_zero, sub_zero] at this
    exact this ▸ int_109

end is_admissible_matrix.period_coordinate_list
