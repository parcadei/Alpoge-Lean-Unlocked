import P.MatrixTransformMul_M76929

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate GeneratedDegreeBound Std period_endomorphism_algebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem witt_lie_lift_bot (m1 : block_coordinate_linearity_and_recovery) (T : WittCoordinateLift (g + r)) : witt_lie_lift ⊥ T = is_admissible_matrix.subobject_of_weighted_submodule T := sup_eq_left.2 fun A hA => by
  obtain ⟨_, rfl, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
  have := ((m1 g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simp only [one_smul, add_zero, mul_zero, add_eq_left] at this
  exact this ▸ zero_mem _

theorem analytic_projector_formula (dot_product_singleton_words : matrix_translation_half_bound) (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (h : s.IsSymm) : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 v s) :=
  (((dot_product_singleton_words g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, h, rfl⟩

theorem common_denominator_sub_add (dot_product_singleton_words : matrix_translation_half_bound) (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (h : s.IsSymm) (t : ℚ) {a} (w S) (ha : PlaceSpecialization a) :
    rel_index_bound_and_finite_cover 1 v s * bounded_aeval_of_common_denominator t a w S * (rel_index_bound_and_finite_cover 1 v s)⁻¹ = bounded_aeval_of_common_denominator t a (w - a * v + t • v) (S + bilinear_operation_bound v w - (2 : ℚ)⁻¹ • bilinear_operation_bound v (a * v) + (2 * t) • s) := by
  rw [(((dot_product_singleton_words g r).1 ℚ).2.2 1 (one_mem _) v s).2.2 t a w S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (analytic_projector_formula dot_product_singleton_words v h).1)]
  simp

theorem siegel_action_compatible (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm)
    (hT : upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) T ∈ theta_coordinate_value_pow_four_transform g r) : local_component_lifting (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) T) = local_component_lifting T ∧ elliptic_quotient_parameter (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) T) = elliptic_quotient_parameter T + exists_positive_trace_ratio v ∧
      is_semisimple_ad_of_commuting (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) T) = exists_bounded_homogeneous_matrix T v + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s) := by
  obtain ⟨a1, a2, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T h
  have e := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) h.2 (elliptic_quotient_parameter T) _ a2).2.2.2.2 1 (one_mem _) v s hs
  rw [show field_range_le_of_ratios_generate _ (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T) = T from a1, ((exists_square_decomposition_of_quartic g).2.2.1 _).1, show toR (1 : upper_half_plane_relation g ℚ) = 1 from map_one MatrixSubmoduleGeometry.rational_matrix_to_real_1,
    Matrix.one_mul, show is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum _ = exists_bounded_homogeneous_matrix T v + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s) by
      rw [exists_bounded_homogeneous_matrix, add_assoc, add_comm (exists_positive_trace_ratio s)]
      exact congrArg _ (Matrix.map_add _ ofReal_add _ _)] at e
  have := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) h.2 (elliptic_quotient_parameter T + exists_positive_trace_ratio v) (exists_bounded_homogeneous_matrix T v + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s)) ((a2.add (IsSymm.map (IsSymm.smul (by
    simp [IsSymm, bilinear_operation_bound, Matrix.mul_assoc, sub_eq_neg_add, add_comm]) _) _)).add ((hs.map _).map _))
  rw [e]
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem exists_residue_relation_for_swap_matrix (x : Ext) : rational_local_matrix_data_of_tensor_conditions := by
  obtain ⟨f, -, -, ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility⟩, -⟩ := x
  intro g r T hT v₀ U s₀ L mU left_mul_linear_map
  have exists_alg_equiv_of_fixed_values : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ v s, s.IsSymm → upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) T ∈ theta_coordinate_value_pow_four_transform g r ∧
      RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 v s) (is_admissible_matrix.subobject_of_weighted_submodule T) (is_admissible_matrix.subobject_of_weighted_submodule (upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) T)) := fun T h v s hs =>
    ⟨((number_field_polynomial_data_2 g r T h).2.2.2 _ (analytic_projector_formula dot_product_singleton_words v hs)).1, by simpa only [witt_lie_lift_bot m1] using (linear_independence_eq g r _ (analytic_projector_formula dot_product_singleton_words v hs)).2.2.1 ⊥ T h⟩
  obtain ⟨h0, c0⟩ := exists_alg_equiv_of_fixed_values T hT v₀ s₀ left_mul_linear_map.1
  obtain ⟨e1, e2, spe_100⟩ := siegel_action_compatible ad_cube_apply_eq_ad_apply f.hL2 hT v₀ left_mul_linear_map.1 h0
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) T = T₀ at h0 c0 e1 e2 spe_100
  have am := ((f.exponential_coordinates g).2.2.2.2 (local_component_lifting T) hT.2).1
  have exi_200 : IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) U L := ⟨am.2.1, left_mul_linear_map.2.1, mU.1, left_mul_linear_map.2.2.1⟩
  refine le_antisymm (((core_condition_22 g r).2.2 T₀ h0).2.1 _ ((((analytic_compatibility g r T₀ h0).2.1 _ _ _ exi_200).1.2
    ⟨e1 ▸ am, e2 ▸ mU.2.1, spe_100 ▸ left_mul_linear_map.2.2.2.1⟩).2.2)) ?_ ▸ c0
  obtain ⟨v₁, s₁, auxiliary_polynomial_substitution_1, hw⟩ := (analytic_compatibility g r T₀ h0).1
  obtain ⟨h1, c1⟩ := exists_alg_equiv_of_fixed_values T₀ h0 v₁ s₁ auxiliary_polynomial_substitution_1
  obtain ⟨d1, d2, d3⟩ := siegel_action_compatible ad_cube_apply_eq_ad_apply f.hL2 h0 v₁ auxiliary_polynomial_substitution_1 h1
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₁ s₁) T₀ = T₁ at h1 c1 d1 d2 d3 hw
  have a1 := ((core_condition_22 g r).2.2 T₁ h1).1
  obtain ⟨t1, -, bracket_quadratic_form_le, -⟩ := (analytic_compatibility g r T₁ h1).2.2.1 _ a1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace bracket_quadratic_form_le := bracket_quadratic_form_le hw
  rw [(analytic_compatibility g r T₁ h1).2.2.2 hw, d1, e1] at t1 bracket_quadratic_form_le
  generalize analytic_composition_bound (is_admissible_matrix.subobject_of_weighted_submodule T₁) = U₁ at t1 bracket_quadratic_form_le
  generalize ana_101 (is_admissible_matrix.subobject_of_weighted_submodule T₁) = L₁ at t1 bracket_quadratic_form_le
  rw [bracket_quadratic_form_le] at a1 c1
  obtain ⟨-, evr_100, blm_100⟩ := ((analytic_compatibility g r T₁ h1).2.1 _ _ _ t1).1.1 a1
  rw [d2, e2] at evr_100
  have h_loc_318 : U ≤ U₁ := frame_submodule_decomposition f (τ := local_component_lifting T) hT.2 mU t1.2.2.1 (v₁ := v₀ + v₁) (by
    rwa [show exists_positive_trace_ratio (v₀ + v₁) = exists_positive_trace_ratio v₀ + exists_positive_trace_ratio v₁ from Matrix.map_add _ Rat.cast_add _ _, ← add_assoc])
  have u0 := Submodule.span_mono (Set.image_mono h_loc_318) mU.2.1
  have u1 : v₁ ∈ U₁ := mem_of_mem_extend_matrix_subspace (K := ℝ) ((Submodule.add_mem_iff_right _ u0).1 evr_100)
  rw [d3, exists_bounded_homogeneous_matrix, add_right_comm, Submodule.add_mem_iff_left _ (twisted_sum_mem_complex_extension (Submodule.smul_mem _ _
    (pairing_mem_extend (t1.2.2.2 _ u1) (e2 ▸ u0)))), spe_100] at blm_100
  have lL : L ≤ L₁ := trace_ratio_decomposition left_mul_linear_map t1.2.1 (fun w hw w' hw' => t1.2.2.2 _ (h_loc_318 hw) _ (h_loc_318 hw')) (s₁ := s₀ + s₁) (by
    rwa [show exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (s₀ + s₁)) = exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s₀) + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s₁) from Matrix.map_add _ (Rat.cast_add (α := ℂ)) _ _, ← add_assoc])
  have mem_subfield_of_algebraic_sequence : s₁ ∈ L₁ := mem_of_mem_extend_matrix_subspace (K := ℂ) ((Submodule.add_mem_iff_right _
    (Submodule.span_mono (Set.image_mono lL) left_mul_linear_map.2.2.2.1)).1 blm_100)
  intro A hA
  obtain ⟨c, -, a, ha, w, hw, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ exi_200).1 A).1 hA
  rw [c1, common_denominator_sub_add dot_product_singleton_words _ auxiliary_polynomial_substitution_1 _ _ _ (exi_200.1 a ha)]
  exact (((m1 g r).2.2.2 _ _ _ _ t1).1 _).2 ⟨c, by simp, a, ha, _, add_mem (sub_mem (h_loc_318 hw) (t1.2.2.1 a ha _ u1))
    (U₁.smul_mem _ u1), _, add_mem (sub_mem (add_mem (lL hS) (t1.2.2.2 _ u1 _ (h_loc_318 hw)))
      (L₁.smul_mem _ (t1.2.2.2 _ u1 _ (t1.2.2.1 a ha _ u1)))) (L₁.smul_mem _ mem_subfield_of_algebraic_sequence), rfl⟩

end is_admissible_matrix.complex_span_of_rational_vectors
