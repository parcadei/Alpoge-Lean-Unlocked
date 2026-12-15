import P.WittCoordinateLift_M39358

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open finite_scale_index finite_scale_index.L Matrix Complex
variable {D : IsHypersurfacePresentation} (K : analytic_matrix_data.ScaledLaurentMonomialData D) {e Ψ g g' g₂ g₂' z z' : transform_compatible D.n ℂ} {J J' J₂ h_arg_6338 : transform_compatible K.N ℂ} (m : AdjointInvariantProjector e Ψ) (p : WittCoordinateLift e g g' J J')
include m
omit K in
theorem AdjointInvariantProjector.pp : e * D.exi_101 D.y₀ = 0 ∧ e * D.pm D.y₀ = 0 ∧ D.pm D.y₀ * e = 0 := by
  have a : D.complex_structure_intertwine D.y₀ * e = 0 := (m.c _).symm.trans m.frame_residual
  simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, sq, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, sub_mul, mul_assoc, mul_assoc_of_mul_eq m.frame_residual, m.frame_residual, a,
    zero_mul, mul_zero, smul_zero, add_zero, sub_zero, neg_zero, and_self]
theorem AdjointInvariantProjector.f670928 : e * f670928 K = 0 ∧ e * K.B = 0 ∧ K.A * e = 0 :=
  ⟨by rw [← basepoint_fixes_matrix, mul_assoc_of_mul_eq m.pp.1, Matrix.zero_mul], by rw [← K.op.2.2.2.2, mul_assoc_of_mul_eq m.pp.2.1, Matrix.zero_mul],
    by rw [← mul_base_projection_eq, Matrix.mul_assoc, m.pp.2.2, Matrix.mul_zero]⟩
omit K in
theorem AdjointInvariantProjector.e2 {x : complex_coordinate_condition D.n ℂ} (h : e *ᵥ x = 0) : e * D.e2 x = e ∧ D.e2 x * e = e := by
  have a : e * ad D.L ℂ x = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mulVec_neg, mulVec_mulVec, m.c, ← mulVec_mulVec, h, mulVec_zero, neg_zero, zero_mulVec]
  have b := (m.c x).symm.trans a
  simp only [IsHypersurfacePresentation.e2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc_of_mul_eq a, a, b, zero_mul, mul_zero,
    smul_zero, add_zero, and_self]
include p
theorem projection_relations_vanish : e * R (g * (f670928 K * Jᵀ)) (g * (K.B * J')) = 0 ∧ (R' (g * (f670928 K * Jᵀ)) (g * (K.B * J')))ᵀ * scaled_mul_mem_filtration D.L ℂ * e = 0 :=
  annihilator_block_relations m.c (by rw [mul_assoc_of_mul_eq p.eg.1, mul_assoc_of_mul_eq (m.f670928 K).1, Matrix.zero_mul]) (by rw [mul_assoc_of_mul_eq p.eg.1, mul_assoc_of_mul_eq (m.f670928 K).2.1, Matrix.zero_mul])
theorem exists_combined_theta_data : let S := S' (g * (f670928 K * Jᵀ)) (g * (K.B * J')); e * S = 0 ∧ S * e = 0 ∧ e * (g * Ψ * g') = e ∧ g * Ψ * g' * e = e ∧
    S * (g * Ψ * g') = 1 - e ∧ g * Ψ * g' * S = 1 - e := by
  intro S
  have a : e * S = 0 := (mul_assoc_of_mul_eq (projection_relations_vanish K m p).1 _).trans (Matrix.zero_mul _)
  have b : S * e = 0 := (Matrix.mul_assoc _ _ _).trans (by rw [(projection_relations_vanish K m p).2, Matrix.mul_zero])
  have u := mul_eq_one_comm.1 p.gg
  have c : g * Ψ * g' * (S + e) = 1 := by
    rw [← mul_one (S + e), ← p.gg, ← mul_assoc (S + e), add_mul, parabolic_action_intertwines p.hm p.gg, p.eg.1.trans p.eg.2.symm, ← mul_add, dual_block_matrix_formula K p.sec_103,
      sub_add_eq_add_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc_of_mul_eq u, one_mul, mul_assoc_of_mul_eq m.zero_free_polydisc_iff_ring_bifiltration, one_mul]
  have d := mul_eq_one_comm.1 c
  have f : e * (g * Ψ * g') = e := by
    have := congrArg (e * ·) d
    simpa only [← mul_assoc e (S + e), mul_add, a, m.eval_product_coeff_relation, zero_add, mul_one] using this
  have f' : g * Ψ * g' * e = e := by
    have := congrArg (· * e) c
    simpa only [mul_assoc _ (S + e), add_mul, b, m.eval_product_coeff_relation, zero_add, one_mul] using this
  exact ⟨a, b, f, f', by rw [← d, add_mul, f, add_sub_cancel_right], by rw [← c, mul_add, f', add_sub_cancel_right]⟩
theorem tendsto_of_flat_valuation_transfer : configuration_permutation_subgroup K e g J J' * stacked_coordinate_matrix K e Ψ g g' J J' = 1 := by
  rw [configuration_permutation_subgroup, stacked_coordinate_matrix, fromCols_mul_fromRows, ← Matrix.mul_assoc, m.eval_product_coeff_relation]
  exact (congrArg (· + e) (exists_combined_theta_data K m p).2.2.2.2.1).trans (sub_add_cancel _ _)
theorem rel (q : WittCoordinateLift e g₂ g₂' J₂ h_arg_6338) (h : SurjectiveParabolicLieEndomorphism D.L z) (u : z * z' = 1) (hs : g₂ * (f670928 K * J₂ᵀ) = z * (g * (f670928 K * Jᵀ)))
    (hy : g₂ *ᵥ block_mem_lie_algebra_iff D.y₀ = z *ᵥ g *ᵥ block_mem_lie_algebra_iff D.y₀) : e * z = z * e ∧ configuration_permutation_subgroup K e g₂ J₂ h_arg_6338 = (z * (1 - e) + e) * configuration_permutation_subgroup K e g J J' ∧
      stacked_coordinate_matrix K e Ψ g₂ g₂' J₂ h_arg_6338 * (z * (1 - e) + e) = stacked_coordinate_matrix K e Ψ g g' J J' ∧
        (z * (1 - e) + e)ᵀ * scaled_mul_mem_filtration D.L ℂ * (z * (1 - e) + e) = scaled_mul_mem_filtration D.L ℂ := by
  have finite_index_system_data := mul_eq_one_comm.1 q.gg
  have ht : g₂ * (K.B * h_arg_6338) = z * (g * (K.B * J')) := by
    obtain ⟨k, hk⟩ : ∃ k, k = g₂' * (z * g) := ⟨_, rfl⟩
    have com_109 : SurjectiveParabolicLieEndomorphism D.L k := hk ▸ (q.hm.exi_104 q.gg).mul (h.mul p.hm)
    have transfer_of_algebraic_independent_images := com_109.scaled_mul_mem_filtration (g' := g' * (z' * g₂)) (by rw [hk]; simp only [mul_assoc, mul_assoc_of_mul_eq p.gg, mul_assoc_of_mul_eq u, one_mul, finite_index_system_data])
    have mem_level_three_of_related : k * D.complex_structure_intertwine D.y₀ = D.complex_structure_intertwine D.y₀ * k := by
      have := com_109 (block_mem_lie_algebra_iff D.y₀)
      rwa [show k *ᵥ block_mem_lie_algebra_iff D.y₀ = block_mem_lie_algebra_iff D.y₀ by rw [hk, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, finite_index_system_data, one_mulVec]] at this
    have valuation_specialization_of_integral_generator : k * D.pm D.y₀ = D.pm D.y₀ * k := by
      simp only [IsHypersurfacePresentation.pm, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, mul_assoc_of_mul_eq mem_level_three_of_related, mem_level_three_of_related]
    have translated_coordinate_estimate : f670928 K * J₂ᵀ = k * (f670928 K * Jᵀ) := by rw [hk, Matrix.mul_assoc, Matrix.mul_assoc, ← hs, mul_assoc_of_mul_eq finite_index_system_data, Matrix.one_mul]
    have ack_lower_bounds : J₂ * (K.A * k) = J * K.A := by
      have := congrArg (fun M => Mᵀ * (scaled_mul_mem_filtration D.L ℂ * k)) translated_coordinate_estimate
      rw [mul_assoc] at transfer_of_algebraic_independent_images
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, transfer_of_algebraic_independent_images, mul_assoc_of_mul_eq (transpose_frame_mul_killing K), transpose_frame_mul_killing] using this
    have ak' : K.A * k = h_arg_6338 * (J * K.A) := by rw [← ack_lower_bounds, mul_assoc_of_mul_eq q.sec_103, Matrix.one_mul]
    have : k * (K.B * J') = K.B * h_arg_6338 := by
      conv_lhs => rw [← K.op.2.2.2.2, Matrix.mul_assoc, mul_assoc_of_mul_eq valuation_specialization_of_integral_generator, ← K.norm_bound_operator_action.2]
      simp only [Matrix.mul_assoc, mul_assoc_of_mul_eq ak', mul_assoc_of_mul_eq K.norm_bound_operator_action.1, Matrix.one_mul, mul_eq_one_comm.1 p.sec_103, Matrix.mul_one]
    rw [← this, hk]; simp only [Matrix.mul_assoc, mul_assoc_of_mul_eq q.gg, Matrix.one_mul]
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := exists_combined_theta_data K m p
  obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := exists_combined_theta_data K m q
  obtain ⟨c1, c2⟩ := projection_relations_vanish K m p
  have curve_point_vanishing_of_fiber_hypotheses := (projection_relations_vanish K m q).2
  rw [configuration_permutation_subgroup, stacked_coordinate_matrix, configuration_permutation_subgroup, stacked_coordinate_matrix]
  rw [hs, ht] at evr_100 blm_100 auxiliary_height_bound polynomial_matrix_data_1 curve_point_vanishing_of_fiber_hypotheses ⊢
  have s := parabolic_action_intertwines (s := g * (f670928 K * Jᵀ)) (τ := g * (K.B * J')) h u
  generalize g * Ψ * g' = σ, g₂ * Ψ * g₂' = σ₂, S' (g * (f670928 K * Jᵀ)) (g * (K.B * J')) = S,
    S' (z * (g * (f670928 K * Jᵀ))) (z * (g * (K.B * J'))) = S₂ at *
  have d1 : e * (z * (1 - e)) = 0 := by rw [← iterate_two_pow_le_ack, mul_assoc_of_mul_eq s.symm, mul_assoc, mul_assoc_of_mul_eq evr_100, zero_mul]
  have d2 : (1 - e) * (z * e) = 0 := by rw [← polynomial_matrix_data_1, mul_assoc, mul_assoc_of_mul_eq s, mul_assoc, a2, mul_zero, mul_zero]
  have specialize_integer_variables : e * z = z * e := by
    rw [mul_sub, mul_sub, mul_one, sub_eq_zero] at d1
    rw [sub_mul, one_mul, sub_eq_zero] at d2
    exact d1.trans d2.symm
  have gradient_eq_fderiv_sum : (1 - e) * e = 0 := by rw [sub_mul, one_mul, m.eval_product_coeff_relation, sub_self]
  have valuation_subring_coordinate_criterion : z * (1 - e) = (1 - e) * z := by rw [mul_sub, sub_mul, specialize_integer_variables, mul_one, one_mul]
  have exists_unimodular_congr_lower_bound_of_diag := h.scaled_mul_mem_filtration u
  have exists_common_period_mod_ideal : (1 - e)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * (1 - e) := by rw [transpose_sub, transpose_one, sub_mul, projection_commutes_form m.c, mul_sub, one_mul, mul_one]
  refine ⟨specialize_integer_variables, ?_, ?_, ?_⟩
  · rw [mul_fromCols, (paired_maps_equivariant h).1, Matrix.add_mul, Matrix.mul_assoc z, Matrix.sub_mul, c1, Matrix.one_mul, sub_zero, add_zero, add_mul,
      mul_assoc, gradient_eq_fderiv_sum, mul_zero, zero_add, m.eval_product_coeff_relation]
  · have t : σ₂ * (z * (1 - e)) = z * ((1 - e) * σ) := by
      conv_lhs => rw [← iterate_two_pow_le_ack, mul_assoc_of_mul_eq s.symm, mul_assoc, mul_assoc_of_mul_eq polynomial_matrix_data_1, ← mul_assoc, ← valuation_subring_coordinate_criterion, mul_assoc]
    rw [fromRows_mul, mul_add e, d1, zero_add, m.eval_product_coeff_relation, Matrix.mul_assoc _ σ₂, mul_add, t, par_102, Matrix.mul_add, curve_point_vanishing_of_fiber_hypotheses, add_zero, (paired_maps_equivariant h).2,
      transpose_mul, Matrix.mul_assoc _ zᵀ, Matrix.mul_assoc _ (zᵀ * _), mul_assoc_of_mul_eq exists_unimodular_congr_lower_bound_of_diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_sub, c2, Matrix.mul_one, sub_zero]
  · have t : (z * (1 - e))ᵀ * scaled_mul_mem_filtration D.L ℂ * e = 0 := by rw [valuation_subring_coordinate_criterion, transpose_mul, mul_assoc, mul_assoc, mul_assoc_of_mul_eq exists_common_period_mod_ideal, mul_assoc, gradient_eq_fderiv_sum, mul_zero, mul_zero]
    rw [transpose_add, add_mul, add_mul, mul_add, t, projection_commutes_form m.c, mul_assoc _ e, mul_add e, d1, zero_add, m.eval_product_coeff_relation, transpose_mul,
      mul_assoc _ zᵀ, mul_assoc _ (zᵀ * _), mul_assoc_of_mul_eq exists_unimodular_congr_lower_bound_of_diag, mul_assoc_of_mul_eq exists_common_period_mod_ideal, mul_assoc, mul_sub (1 - e), gradient_eq_fderiv_sum, add_zero, ← mul_add]
    simp
theorem image_kernel_factorizations (v : complex_coordinate_condition D.n ℂ) : ((∃ u, g *ᵥ f670928 K *ᵥ u = v) ↔ ∃ u, (configuration_permutation_subgroup K e g J J' * coordinate_degree_condition K) *ᵥ u = v) ∧
    (K.A *ᵥ g' *ᵥ v = 0 ↔ ∃ u, (configuration_permutation_subgroup K e g J J' * evaluation_pair_mem_relation K) *ᵥ u = v) := by
  have u := mul_eq_one_comm.1 p.gg
  have a : configuration_permutation_subgroup K e g J J' * coordinate_degree_condition K = g * (f670928 K * (Jᵀ * (K.Bᵀ * scaled_mul_mem_filtration D.L ℂ))) := by
    simp only [configuration_permutation_subgroup, R, coordinate_degree_condition, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have t : K.A * (g' * configuration_permutation_subgroup K e g J J') = fromCols (fromCols (fromCols 0 J') 0) 0 := by
    rw [configuration_permutation_subgroup, (paired_maps_equivariant p.hm).1, mul_fromCols, mul_assoc_of_mul_eq u, Matrix.one_mul, mul_fromCols, left_mul_block_matrix, ← p.eg.2, mul_assoc_of_mul_eq u, one_mul, (m.f670928 K).2.2]
  refine ⟨⟨fun ⟨w, h⟩ => ⟨f670928 K *ᵥ J'ᵀ *ᵥ w, ?_⟩, fun ⟨w, h⟩ => ⟨_, by rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec]⟩⟩,
    fun h => ⟨stacked_coordinate_matrix K e Ψ g g' J J' *ᵥ v, ?_⟩, fun ⟨w, h⟩ => ?_⟩
  · rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (K.Bᵀ * _) (f670928 K), transpose_mul_form_mul_eq_one, one_mulVec, mulVec_mulVec w Jᵀ,
      ← transpose_mul, p.sec_103, transpose_one, one_mulVec]
  · have o : configuration_permutation_subgroup K e g J J' *ᵥ stacked_coordinate_matrix K e Ψ g g' J J' *ᵥ v = v := by rw [mulVec_mulVec, tendsto_of_flat_valuation_transfer K m p, one_mulVec]
    generalize stacked_coordinate_matrix K e Ψ g g' J J' *ᵥ v = w at o
    rw [← o, mulVec_mulVec w, mulVec_mulVec w, t, fromCols_mulVec,         fromCols_mulVec, fromCols_mulVec] at h
    simp only [zero_mulVec, add_zero, zero_add] at h
    have := congrArg (J *ᵥ ·) h
    simp only [mulVec_mulVec, mul_eq_one_comm.1 p.sec_103, one_mulVec,     mulVec_zero] at this
    rw [← mulVec_mulVec, ← o]
    refine congrArg _ (funext fun c => ?_)
    rw [evaluation_pair_mem_relation, mulVec_diagonal]
    rcases c with ((c | c) | c) | c
    exacts [one_mul _, (zero_mul _).trans (congrFun this c).symm,          one_mul _, one_mul _]
  · rw [← h, mulVec_mulVec w, mulVec_mulVec w, ← Matrix.mul_assoc g', ← Matrix.mul_assoc, t]
    refine (congrArg (· *ᵥ w) (Matrix.ext fun i c => ?_)).trans (zero_mulVec w)
    rw [evaluation_pair_mem_relation, mul_diagonal]
    rcases c with ((c | c) | c) | c <;> simp

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
