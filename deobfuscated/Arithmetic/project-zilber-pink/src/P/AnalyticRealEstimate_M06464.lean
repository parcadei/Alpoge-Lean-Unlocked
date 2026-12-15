import P.PermutedCoordinateValuationGap_M68241
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Sym_100.B finite_scale_index.holds_after_finite_extension finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5 finite_scale_index.holds_after_finite_extension.AnalyticMap_3 finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at)
variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) {t : transform_compatible D.n ℝ} (g : differential_height_family_condition D t) {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include g h

theorem analytic_at_transformed_coordinate : AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v := by
  have weighted_projectors_mul_inverse := L.zilber_pink_height_bound_holds_2
  obtain ⟨F, -, hF⟩ := left c
  have is_term_eval_section : ∀ u, ProductFieldAutomorphism D (D.e2 (c.B *ᵥ u)) := fun u => (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ base_point_mem_1).2.1 _ (negative_eigenvector_fixed_by_projection (complex_structure_basis_mul_vec c u)))
  have ga : ∀ u, ProductFieldAutomorphism D (t.map ofReal * D.e2 (c.B *ᵥ u)) := fun u => N.AnalyticDerivatives.matrix_condition_mul_1 (product_automorphism_of_real_1 g.1) (is_term_eval_section u)
  have tg : ∀ u ∈ c.Ω, real_pair_transform_condition D (t.map ofReal * D.e2 (c.B *ᵥ u)) D.y₀ (t *ᵥ c.pt u) := fun u hu => by
    have tr := (((L.hypersurface_analytic_matrix_condition D).1 _ base_point_mem_1).2 _ (c.bij.1 u hu).1).2.1
    rw [lower_right_block c hu] at tr
    exact (analytic_on_complex_ball.Y.action_iff_mul_action weighted_projectors_mul_inverse base_point_mem_1 (is_term_eval_section u) tr (product_automorphism_of_real_1 g.1)).1 (real_pair_transform_of_mul_vec g (c.bij.1 u hu).1)
  have ana_103 : theta_conjugation_relation (analytic_at_subalgebra v) fun u => t.map ofReal * D.e2 (c.B *ᵥ u) := (theta_conjugation_relation.const _).mul (local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 (polynomial_expression_bound_map_of_monomials c.B.mulVecLin v)))
  refine ((polynomial_expression_bound_map_of_monomials F _).comp (analytic_on_complex_ball.Y.eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap base_point_mem_1 ana_103 ga (tg v h)).2.2).congr ((c.op.1.eventually_mem h).mono fun u hu => ?_)
  show F (D.co D.y₀ (analytic_on_complex_ball.Y.transform_point D.y₀ (t.map ofReal * D.e2 (c.B *ᵥ u)))) = c.cd (t *ᵥ c.pt u)
  rw [analytic_on_complex_ball.Y.symplectic_transform_formula weighted_projectors_mul_inverse base_point_mem_1 (ga u) (tg u hu)]
  exact hF _ (g.2 _ (c.bij.1 u hu).1)

theorem factor_mul_jacobian_det_eq_one : D.automorphy_factor_pow_ne_zero_and_continuous (t.map ofReal) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap).det = 1 := by
  have hc := L.lie_norm_bound
  have ce := L.lie_matrix_norm_bound
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 _ (g.2 _ (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (t *ᵥ c.pt v)) v
    (c.ana_103.1 _ m1).differentiableAt.hasFDerivAt
    ((analytic_at_transformed_coordinate c g h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap t.mulVecLin).hasFDerivAt.comp v
        (c.ana_103.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (g.2 _ (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (t *ᵥ c.pt v)) (A *ᵥ w) = t *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have spe_100 : ∀ η w, D.complex_structure_intertwine D.y₀ *ᵥ η = I • η →
      killing_pairing_ne_zero D (t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = killing_pairing_ne_zero D η (c.B *ᵥ w) := fun η w e => by
    have f := valuation_comparison_of_linear_forms c hc ce h e
    have p := exi_114 c hc ce m1 (u := t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [dot_product_singleton_words, IsHypersurfacePresentation.complex_structure_intertwine, L.complexify_mul_vec_1, mulVec_mulVec, ← (product_automorphism_of_real_1 g.1).2, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := wei_121 (E := (D.complex_structure_intertwine D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) local_polynomial
      (mem_of_coordinate_extension D.mem) (shift (complex_structure_basis_mul_vec c v)) (complex_structure_basis_mul_vec c w)
    have z' : ∀ x, killing_pairing_ne_zero D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killing_pairing_ad_skew, z, map_zero]
    rw [e2, L.complexify_mul_vec_1, pairing_matrix_transform, N.AnalyticDerivatives.automorphism_preserves_form (product_automorphism_of_real_1 g.1), ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((exi_114 c hc ce h f w).symm.trans p)]
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := is_unit_of_specialized_block_matrix c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.exi_101 D.y₀ * t.map ofReal * D.e2 (c.B *ᵥ v) * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀))ᵀ * scaled_mul_mem_filtration D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = scaled_mul_mem_filtration D.L ℂ := exists_endomorphism_of_transcendence_basis fun u x => by
    have b : ∀ s w, killing_pairing_ne_zero D (D.exi_101 D.y₀ *ᵥ s) (c.B *ᵥ w) = killing_pairing_ne_zero D s (c.B *ᵥ w) := fun s w => by
      rw [← pairing_projection_adjoint, negative_eigenvector_fixed_by_projection (complex_structure_basis_mul_vec c w)]
    have a := spe_100 _ (G *ᵥ x) (complex_structure_mul_projection D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← pairing_matrix_transform, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = killing_pairing_ne_zero D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, pairing_projection_adjoint, projection_eq_self_of_eigenvector (complex_structure_mul_projection D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, lower_right_block c h]
  exact mul_right_cancel₀ (killing_det_ne_zero D.mem) (this.trans (one_mul _).symm)

omit g h in
theorem analytic_real_estimate : analytic_chart_action_and_jacobian_identity := fun _ c _ g _ h => ⟨analytic_at_transformed_coordinate c g h, by
  rw [mul_comm, ← factor_mul_jacobian_det_eq_one c g h, LinearMap.det_toMatrix']⟩

end finite_scale_index.Z.PolynomialDifferentials_2
