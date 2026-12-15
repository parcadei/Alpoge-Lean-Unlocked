import P.MapPolynomialFamilyComp_M83305
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem complex_matrix_submodule_result : submodule_matrix_constraint := by
  rintro ⟨fr, -, -, ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, -⟩, -, ⟨-, evr_100, -⟩, -⟩ card_budget_le prod_map_permuted_ratio - g₀ g₁ r
  have auxiliary_polynomial_substitution_1 := fun {g} {T : WittCoordinateLift (g + r)} h => ((ad_cube_apply_eq_ad_apply g r).1 T h).2.1
  have sg : ∀ T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r, ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, map_polynomial_family_comp (local_component_lifting T₀) (local_component_lifting T₁) ∈ exi_130 (g₀ + g₁) := fun T₀ h₀ T₁ h₁ =>
    local_lift_preserves_composition T₀ T₁ ▸ (((card_budget_le g₀ r g₁ r).1 T₀ T₁).1.2 ⟨h₀, h₁⟩).2
  refine ⟨fun T₀ h₀ T₁ h₁ => ?_, fun T hT h => ?_⟩
  · obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := (ad_cube_apply_eq_ad_apply _ r).2.1 _ (sg T₀ h₀ T₁ h₁)
      (exi_102 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * elliptic_quotient_parameter T₀ + exi_102 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * elliptic_quotient_parameter T₁) _ ((auxiliary_polynomial_substitution_1 h₀).add (auxiliary_polynomial_substitution_1 h₁))
    rw [← period_parameter_block_sum h₀ h₁] at a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack
    have iterate_ack_le_higher_ack := (congrArg complex_of_rooted_direction_system a2).trans (block_period_eq_sum (τ₀ := local_component_lifting T₀) (τ₁ := local_component_lifting T₁) h₀.2 h₁.2)
    refine ⟨a1, iterate_ack_le_higher_ack, a3, le_one_sub_inv_mul, ?_, fun S hS => ?_, fun M o c => ?_, fun β D hβ hD => ?_⟩
    · have r1 : ∀ {m n : Type} (A B : Matrix m n ℝ), exists_nonzero_twisted_power_sum (A + B) = exists_nonzero_twisted_power_sum A + exists_nonzero_twisted_power_sum B := fun A B => by ext; simp [exists_nonzero_twisted_power_sum]
      have r2 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : upper_half_plane_relation a ℝ), exists_nonzero_twisted_power_sum (up f A) = up f (exists_nonzero_twisted_power_sum A) := fun f => map_matrix_up ofRealHom
      have add_le_mul_add_div : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : is_admissible_matrix.is_projective_tensor_power a r ℝ), exists_nonzero_twisted_power_sum (exi_102 ℝ f * A) = exi_102 ℂ f * exists_nonzero_twisted_power_sum A := fun f A =>
        (Matrix.map_mul (f := ofRealHom)).trans (by rw [map_relation_matrix_1]; rfl)
      have mul_pow_add_sq_le : is_admissible_matrix.toC (quotient_curve_label (g₀ + g₁) r) = bounded_aeval_of_common_denominator 1 0 0 0 := (map_block_construction_1 _ _ _ _ (Rat.castHom ℂ).toAddMonoidHom).trans (by simp)
      rw [(number_field_polynomial_data_2 _ r _ a1).2.2.1, (number_field_polynomial_data_2 _ r _ h₀).2.2.1, (number_field_polynomial_data_2 _ r _ h₁).2.2.1, iterate_ack_le_higher_ack, a3, le_one_sub_inv_mul, block_embedding_product_expansion, block_product_restriction, embed_block_matrix, embed_block_matrix, mul_pow_add_sq_le,
        period_coordinate_list.block_matrix_add (m1 := m1), period_coordinate_list.smul_bounded_aeval (m1 := m1), period_coordinate_list.has_complexity_bound_subring (m1 := m1)]
      simp only [r1, r2, add_le_mul_add_div]
      congr 1
      · simp
      · simp
      · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
      · module
    · obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply _ r).2.1 (local_component_lifting T₀) h₀.2 (elliptic_quotient_parameter T₀) _ ((auxiliary_polynomial_substitution_1 h₀).add hS)
      obtain ⟨d1, d2, d3, analytic_complexity_bound, -⟩ := (ad_cube_apply_eq_ad_apply _ r).2.1 (local_component_lifting T₁) h₁.2 (elliptic_quotient_parameter T₁) _ ((auxiliary_polynomial_substitution_1 h₁).add hS.neg)
      rw [((ad_cube_apply_eq_ad_apply _ r).1 _ h₀).2.2.2, ((ad_cube_apply_eq_ad_apply _ r).1 _ h₁).2.2.2, period_parameter_block_sum c1 d1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, d2, d3, analytic_complexity_bound, period_parameter_block_sum h₀ h₁,
        add_add_add_comm, add_neg_cancel, add_zero]
    · rw [(((evr_100 _ r).1 _ a1).2.2.2 M _).1, (((evr_100 _ r).1 _ h₀).2.2.2 M _).1, (((evr_100 _ r).1 _ h₁).2.2.2 M _).1, a2, le_one_sub_inv_mul,
        ← (congrArg _ a3).trans (block_inclusions_transpose_recover _ _).1, ← (congrArg _ a3).trans (block_inclusions_transpose_recover _ _).2, transpose_inclusion_mul, transpose_inclusion_mul, mul_mul_mul_comm,
        ← B.determinant_product_equations_add, add_mulVec, dotProduct_add, add_div, exi_113, exi_113, exi_113, weight_lt_of_boundary_bound, weight_lt_of_boundary_bound, weight_lt_of_boundary_bound, map_polynomial_family_comp, prod_map_permuted_ratio _ _ (local_component_lifting T₀) h₀.2 (local_component_lifting T₁) h₁.2,
        mul_mul_mul_comm (ex _), ← B.determinant_product_equations_add, B.characteristic_locus_eq_local_eval, B.characteristic_locus_eq_local_eval, B.characteristic_locus_eq_local_eval]
      congr 3
      simp [dotProduct, mulVec, Fin.sum_univ_add, B.box_divisibility_of_separation, B.is_term_grouped_coefficients]
      ring
    · obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((dot_product_singleton_words g₁ r).1 ℚ).1 β).1 hβ
      have s1 := symplectic_block_embedding_mem (a := g₀) hγ
      obtain ⟨c0, curve_point_bound_of_auxiliary_bounds, -⟩ := ((fr.hL2 g₁).2.2.2 γ hγ).2 (local_component_lifting T₁) h₁.2
      have valuation_extension_of_approximation := ((ad_cube_apply_eq_ad_apply _ r).2.1 (local_component_lifting T₁) h₁.2 (elliptic_quotient_parameter T₁) _ (auxiliary_polynomial_substitution_1 h₁)).2.2.2.2 γ hγ b c hc
      rw [((ad_cube_apply_eq_ad_apply _ r).1 _ h₁).1] at valuation_extension_of_approximation
      obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply _ r).2.1 _ c0 (toR γ * elliptic_quotient_parameter T₁ + exists_positive_trace_ratio b) _ ((auxiliary_polynomial_substitution_1 h₁).add (((hc.map (Rat.cast : ℚ → ℝ)).add
        ((period_coordinate_list.transpose_bilinear_operation (m1 := m1) (v := exists_positive_trace_ratio b) (v' := toR γ * elliptic_quotient_parameter T₁)).smul (2 : ℝ)⁻¹)).map ofReal))
      refine ⟨rel_index_bound_and_finite_cover (definable_bounded_exists g₀ γ) (exi_102 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) c,
        (((dot_product_singleton_words _ r).1 ℚ).1 _).2 ⟨_, s1, _, c, hc, rfl⟩, ?_, ?_⟩
      · obtain ⟨padic_field_derivation, X, x1, deformed_anticommutator⟩ := ideal_point_iff_exists_matrix_bound.1 hD
        obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := (block_matrix_bound_iff x1).1 deformed_anticommutator
        have ist_101 : rational_matrix_size_bound 1 (exi_102 ℚ (Fin.natAdd g₀ : Fin g₁ → _)) := period_coordinate_list.rational_matrix_size_one.sub' _ _
        have i0 : rational_matrix_size_bound 1 (exi_102 ℚ (Fin.castAdd g₁ : Fin g₀ → _)) := period_coordinate_list.rational_matrix_size_one.sub' _ _
        have map_zeta_ratio_inv_action := (((i0.mul period_coordinate_list.rational_matrix_size_one).mul i0.trdeg_of_independent_coordinate_polynomials).smul D).add ((ist_101.mul mixed_anticommutator_eq_scaled_delta).mul ist_101.trdeg_of_independent_coordinate_polynomials)
        have determinant_product_equations_of_fintype := ist_101.mul y2
        have unit_equation_ratio_height_le := h_le_4472.mul ist_101.trdeg_of_independent_coordinate_polynomials
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at map_zeta_ratio_inv_action
        rw [Matrix.mul_smul] at determinant_product_equations_of_fintype
        rw [Matrix.smul_mul] at unit_equation_ratio_height_le
        refine ideal_point_iff_exists_matrix_bound.2 ⟨padic_field_derivation, X + (_ + (_ + _)), x1.trans (Nat.le_add_right _ _), (block_matrix_bound_iff (x1.trans (Nat.le_add_right _ _))).2
          ⟨map_zeta_ratio_inv_action.mono (le_add_left (Nat.le_add_right _ _)), determinant_product_equations_of_fintype.mono (le_add_left (le_add_left (Nat.le_add_right _ _))),
            Eq.mp (congrArg (fun A => rational_matrix_size_bound _ ((D : ℚ) • A)) ?_) (unit_equation_ratio_height_le.mono (le_add_left (le_add_left (Nat.le_add_left _ _)))),
            Eq.mp (congrArg (fun A => rational_matrix_size_bound _ ((D : ℚ) • (c - (2 : ℚ)⁻¹ • A))) ?_) (distinguished_value_2.mono (Nat.le_add_right _ _))⟩⟩
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), transpose_reindex_mul_symplectic, definable_bounded_exists, up, up]
          simp only [Matrix.mul_assoc, (block_inclusions_transpose_recover _ _).2, Matrix.neg_mul]
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), transpose_reindex_mul_symplectic]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ᵀ (exi_102 _ _), transpose_mul_eq_one_of_injective (Fin.natAdd_injective g₁ g₀), Matrix.one_mul]
      · have t1 : toR (definable_bounded_exists g₀ γ) = up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ) :=
          (Matrix.map_add _ (map_add (Rat.castHom ℝ)) _ _).trans (by
            rw [map_matrix_up, map_matrix_up, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
        have t2 : exists_positive_trace_ratio (exi_102 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) = exi_102 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * (0 : is_admissible_matrix.is_projective_tensor_power g₀ r ℝ) + exi_102 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * exists_positive_trace_ratio b :=
          (Matrix.map_mul (f := Rat.castHom ℝ)).trans (by rw [map_relation_matrix_1, Matrix.mul_zero, zero_add]; rfl)
        have matrix_submodule_bound_combined : IsUnit (toR γ).det := (Rat.castHom ℝ).map_det γ ▸ (SymplecticGroup.symplectic_det hγ).map (Rat.castHom ℝ)
        obtain ⟨d0, valuation_bound_of_zero_free_polydisc, -⟩ := ((fr.hL2 _).2.2.2 _ s1).2 _ (sg T₀ h₀ T₁ h₁)
        have d1 := sg T₀ h₀ _ c1
        rw [iterate_two_pow_le_ack _ s1 _ c hc, valuation_extension_of_approximation]
        erw [period_parameter_block_sum h₀ c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation]
        rw [c2] at d1
        rw [t1, t2, block_embedding_product_expansion, block_product_restriction, period_coordinate_list.tensor_pairing_zero_left, (fr.coefficient_norm_4 _).2.1 d0 d1 (by
          rw [valuation_bound_of_zero_free_polydisc, block_period_eq_sum (τ₀ := local_component_lifting T₀) (τ₁ := local_component_lifting T₁) h₀.2 h₁.2, block_period_eq_sum (τ₀ := local_component_lifting T₀) h₀.2 c0, curve_point_bound_of_auxiliary_bounds, t1,
            inv_eq_right_inv (B := up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ)⁻¹) (by
              rw [block_diagonal_mul_3, mul_nonsing_inv _ matrix_submodule_bound_combined, mul_one, sum_embedded_identities]), block_diagonal_mul_3, block_diagonal_mul_3, one_mul, mul_one])]
        congr 1
        · simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.one_mul]; abel
        · rw [zero_add, add_assoc]; rfl
  · have e0 := block_sum_reindex_expansion (R := ℝ) (a := g₀) (b := g₁) 0 0 0 0 1 0 0 1
    rw [fromBlocks_zero, fromBlocks_one, up_zero, zero_add, show map_polynomial_family_comp (0 : Matrix (Fin g₀) (Fin g₀) ℝ)
      (0 : Matrix (Fin g₁) (Fin g₁) ℝ) = 0 by simp [map_polynomial_family_comp]] at e0
    rw [← e0, complex_of_rooted_direction_system, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    have u : IsUnit ((local_component_lifting T).map im).det := hT.2.2.det_pos.ne'.isUnit
    have shifted_commutator_sandwich_eq_zero : (local_component_lifting T).map im * map_polynomial_family_comp 0 1 = map_polynomial_family_comp 0 1 * (local_component_lifting T).map im := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * map_polynomial_family_comp 0 1) u, mul_assoc _ (map_polynomial_family_comp 0 1), ← h.2.2.1, mul_nonsing_inv_cancel_left _ _ u]
    have mul_106 : (local_component_lifting T).map re * map_polynomial_family_comp 0 1 = map_polynomial_family_comp 0 1 * (local_component_lifting T).map re := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * map_polynomial_family_comp 0 1) u, mul_assoc _ (map_polynomial_family_comp 0 1), ← h.2.2.1, ← mul_assoc, h.1, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ u]
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ x y, local_component_lifting T (Fin.castAdd g₁ x) (Fin.natAdd g₀ y) = 0 := fun x y => Complex.ext
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, map_polynomial_family_comp, Matrix.one_apply] using congrFun₂ mul_106 (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, map_polynomial_family_comp, Matrix.one_apply] using congrFun₂ shifted_commutator_sandwich_eq_zero (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
    have scaled_product_le_scaled_sq : ∀ x y, local_component_lifting T (Fin.natAdd g₀ y) (Fin.castAdd g₁ x) = 0 := fun x y => (hT.2.1.apply _ _).trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection x y)
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply _ r).2.1 ((local_component_lifting T).submatrix (Fin.castAdd g₁) (Fin.castAdd g₁))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.castAdd_injective _ _)⟩ ((exi_102 ℝ (Fin.castAdd g₁ : Fin g₀ → _))ᵀ * elliptic_quotient_parameter T) _ (auxiliary_polynomial_substitution_1 hT)
    obtain ⟨d1, d2, d3, analytic_complexity_bound, -⟩ := (ad_cube_apply_eq_ad_apply _ r).2.1 ((local_component_lifting T).submatrix (Fin.natAdd g₀) (Fin.natAdd g₀))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.natAdd_injective _ _)⟩ ((exi_102 ℝ (Fin.natAdd g₀ : Fin g₁ → _))ᵀ * elliptic_quotient_parameter T) 0 isSymm_zero
    refine ⟨_, c1, _, d1, ?_⟩
    rw [period_parameter_block_sum c1 d1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, d2, d3, analytic_complexity_bound, ← split, add_zero, show map_polynomial_family_comp _ _ = local_component_lifting T from
      matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq]), ((ad_cube_apply_eq_ad_apply _ r).1 _ hT).1]

end is_admissible_matrix.PointedDifferentialAlgebra
