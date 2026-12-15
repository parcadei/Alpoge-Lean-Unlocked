import P.GradedFractionGenerators_M58596
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.ExistsUniformTraceBound_M45529
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.Ab
open Matrix Complex Filter Topology Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {y : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℝ} {v : Fin c.N → ℂ}

theorem projection_mul_vec_idempotent (h : y ∈ D.X) (x : complex_coordinate_condition D.n ℂ) : D.pm y *ᵥ D.pm y *ᵥ x = D.pm y *ᵥ x := holds_after_finite_extension.NaturalScalarFamilyCondition.negative_eigenvector_fixed_by_projection (holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_negative_projection (field_range_le_of_ratios_generate h) x)
theorem complex_structure_equivariant (a : N.ProductFieldAutomorphism D g) (y : complex_coordinate_condition D.n ℝ) : g.map ofReal * D.complex_structure_intertwine y = D.complex_structure_intertwine (g *ᵥ y) * g.map ofReal := by
  have := congrArg ofRealHom.mapMatrix (a.2 y)
  rw [map_mul, map_mul] at this
  rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, L.ad_complexification, L.ad_complexification]
  exact this
theorem product_automorphism_of_real (a : N.ProductFieldAutomorphism D g) : N.ProductFieldAutomorphism D (g.map ofReal) :=
  ⟨(isUnit_iff_isUnit_det _).1 (((isUnit_iff_isUnit_det g).2 a.1).map ofRealHom.mapMatrix), fun x => by
    rw [holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition x, mulVec_add, mulVec_smul, ← L.complexify_mul_vec_1, ← L.complexify_mul_vec_1, ad_eq_structure_matrix, ad_eq_structure_matrix, map_add, map_add, map_smul, map_smul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg₂ (· + I • ·) (complex_structure_equivariant a _) (complex_structure_equivariant a _)⟩
theorem automorphism_intertwines_projection (a : N.ProductFieldAutomorphism D g) (y : complex_coordinate_condition D.n ℝ) : g.map ofReal * D.pm y = D.pm (g *ᵥ y) * g.map ofReal := by
  simp only [IsHypersurfacePresentation.pm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, complex_structure_equivariant a, (SemiconjBy.pow_right (complex_structure_equivariant a y) 2).eq]
theorem map_matrix_intertwining (R : Type) [Field R] [CharZero R] {α : transform_compatible D.n ℚ} {γ δ : matrix_transformation_group D.n} (e : inv_height_bound_iff_mul_mem δ * α = α * inv_height_bound_iff_mul_mem γ) :
    exists_congruent_lift_of_small_coordinates R δ * α.map (Rat.cast : ℚ → R) = α.map (Rat.cast : ℚ → R) * exists_congruent_lift_of_small_coordinates R γ := by
  have k : ∀ γ : matrix_transformation_group D.n, (Rat.castHom R).mapMatrix (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates R γ := fun γ => Matrix.ext fun i j => Rat.cast_intCast _
  have := congrArg (Rat.castHom R).mapMatrix e
  rw [map_mul, map_mul, k, k] at this
  exact this

include hc ce
theorem exists_fraction_of_adjoin_eq (h : y ∈ D.X) : ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * (D.pm y * c.B) = 1 ∧ D.pm y * c.B * G = D.pm y := by
  obtain ⟨F, hF⟩ := (D.pm y * c.B).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e =>
    c.op.2.2.2.1 ((holds_after_finite_extension.NaturalScalarFamilyCondition.trans hc ce exists_bounded_polynomial_coefficients h (holds_after_finite_extension.AnalyticContinuation_1.complex_structure_basis_mul_vec c w) ((mulVec_mulVec _ _ _).trans e)).trans (mulVec_zero _).symm))
  have e : ∀ w, F (D.pm y *ᵥ c.B *ᵥ w) = w := fun w => by rw [mulVec_mulVec]; exact LinearMap.congr_fun hF w
  refine ⟨LinearMap.toMatrix' F * D.pm y, ext_iff_mulVec.2 fun w => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, projection_mul_vec_idempotent h, e, one_mulVec]
  · obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (holds_after_finite_extension.NaturalScalarFamilyCondition.interpolation_bound_of_height hc ce exists_bounded_polynomial_coefficients h).isUnit) x
    obtain ⟨w, a⟩ := holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c hc ce z
    have : D.pm y *ᵥ x = D.pm y *ᵥ c.B *ᵥ w := by
      rw [← hz]
      simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub, projection_mul_vec_idempotent h, a, sub_self, add_zero]
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, this, e]

theorem lam (h : v ∈ c.Ω) (w : Fin c.N → ℂ) :
    D.pm (c.pt v) *ᵥ block_mem_lie_algebra_iff (fderiv ℝ c.pt v w) = I • D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_is_unit_1 (D := D))) (dotProduct_eq _ _ fun u => ?_)
  rw [dotProduct_comm, dotProduct_comm _ u, ← toBilin'_apply', ← toBilin'_apply']
  change holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ne_zero D _ _ = holds_after_finite_extension.AnalyticContinuation_1.killing_pairing_ne_zero D _ _
  rw [map_smul, holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint, holds_after_finite_extension.AnalyticContinuation_1.exi_114 c hc ce h (holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_mul_projection (field_range_le_of_ratios_generate (c.bij.1 v h).1) u), smul_eq_mul]

theorem aev_100 (a : differential_height_family_condition D g) (h : v ∈ c.Ω) {G : Matrix (Fin c.N) (Fin D.n) ℂ} (e : G * (D.pm (g *ᵥ c.pt v) * c.B) = 1) :
    HasFDerivAt (fun v => c.cd (g *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  have m := fun x (hx : x ∈ c.Ω) => a.2 _ (c.bij.1 x hx).1
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.ana_103.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (F.restrictScalars ℝ) _).comp
      (holds_after_finite_extension.AnalyticDifferentiation_5.analytic_at_symmetric_coordinate hc ce exists_bounded_polynomial_coefficients (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v
    (c.ana_103.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w)
  rw [e2, dot_product_singleton_words, L.complexify_mul_vec_1, mulVec_mulVec, ← automorphism_intertwines_projection a.1, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]

theorem abs_val_form_le (a : differential_height_family_condition D g) : DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v h =>
  let ⟨_, e, _⟩ := exists_fraction_of_adjoin_eq c hc ce (a.2 _ (c.bij.1 v h).1)
  (aev_100 c hc ce a h e).differentiableAt.differentiableWithinAt

include c in
theorem affine_pullback_mem_mul_vec (h : differential_height_family_condition D g) {f : complex_coordinate_condition D.n ℝ → ℂ} (m : f ∈ D.affine_pullback_mem) : (fun y => f (g *ᵥ y)) ∈ D.affine_pullback_mem := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (wed_100 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v wed_100).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pull_differentiable_germ_iff c).2 ((((pull_differentiable_germ_iff c).1 a).comp (abs_val_form_le c hc ce h) fun v wed_100 => (mm v wed_100).1).congr
    fun v wed_100 => congrArg f (mm v wed_100).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem height_estimate_of_quartic_duplication (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cm : graded_fraction_analytic_extension_condition) : SL := fun D α h => by
  have a : differential_height_family_condition D (exists_positive_trace_ratio α) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijective_mul_vec_and_image_cover h).1.1),
    L.hom_intertwines_ad h.2.2⟩, h.2.2.2⟩
  have q : (exists_positive_trace_ratio α).map ofReal = α.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j => ofReal_ratCast _
  have u := product_automorphism_of_real a.1
  have z := fun y hy => (cn D).1 _ u y hy _ (((cn D).2.1 _ a).2 y hy)
  rw [q] at u z
  refine ⟨fun M p => ?_, fun c y hy => ⟨(z y hy).1, AnalyticAt.pi fun p => ?_, fun e => ?_⟩⟩
  · obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
    obtain ⟨M', p', -, b⟩ := (cm D D α h).2 M p
    refine ⟨M', p', fun k f m => ⟨mem_of_eq_on_domain (affine_pullback_mem_mul_vec c hc ce a ((intertwining_condition D).mul_mem m.1 ((intertwining_condition D).pow_mem
      (automorphy_factor_mem cn (α.map (Rat.cast : ℚ → ℂ))⁻¹) k))) fun y hy => ?_, fun γ i y hy => ?_⟩⟩
    · have e := (z y hy).2.1 (α.map (Rat.cast : ℚ → ℂ))⁻¹
      rw [nonsing_inv_mul _ u.1, automorphy_factor_one cn hy] at e
      beta_reduce
      rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
    · obtain ⟨δ, i', e⟩ := b γ i
      have e1 := (z y hy).2.1 (local_parameter D δ)
      have e2 : exists_positive_trace_ratio α *ᵥ arithmeticAction_1 γ y = arithmeticAction_1 δ (exists_positive_trace_ratio α *ᵥ y) :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (map_matrix_intertwining ℝ e).symm).trans (mulVec_mulVec _ _ _).symm)
      rw [show local_parameter D δ * _ = _ * local_parameter D γ from map_matrix_intertwining ℂ e, (valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) hy).2.1] at e1
      beta_reduce
      rw [e2, m.2 δ i' _ (a.2 y hy), ← local_parameter, ← local_parameter, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (z _ (matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) hy)).1) (pow_ne_zero _ (z y hy).1), mul_right_comm, ← mul_pow, ← e1,
        mul_pow]
      ring
  · obtain ⟨-, -, -, -, m⟩ := dyadic_quadratic_valuation_bound D c
    exact (m fun y => c.cd (exists_positive_trace_ratio α *ᵥ y) p).1 ((pull_differentiable_germ_iff c).2 (differentiableOn_pi.1 (abs_val_form_le c hc ce a) p)) _ (c.bij.2 y hy).1
  · obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 y hy
    obtain ⟨G, g1, g2⟩ := exists_fraction_of_adjoin_eq c hc ce hy
    rw [(aev_100 c hc ce a m1 (G := G) (by rw [dot_product_singleton_words, e, g1])).fderiv, dot_product_singleton_words, q]
    exact Eq.trans (b := (G * (α.map (Rat.cast : ℚ → ℂ) * (D.pm y * c.B))).trace)
      (Finset.sum_congr rfl fun p _ => congrFun (mulVec_single_one _ p) p)
      ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, g2]))

end finite_scale_index.fib_100.Ab
