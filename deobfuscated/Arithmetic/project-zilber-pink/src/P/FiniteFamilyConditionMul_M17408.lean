import P.AnalyticAtLinearApplyOfLocalSum_M81918
import P.ExistsSectionDerivativeMatrix_M71544
import P.LieNormBound_M15518
import P.MemHomogeneousSystem_M78420
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.weight_submonoid.Q
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H finite_scale_index.weight_submonoid.P
open finite_scale_index.L (lie_norm_bound lie_matrix_norm_bound)
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound)
variable {D : IsHypersurfacePresentation} {g g' : transform_compatible D.n ℝ}

theorem real_matrix_cast_mul (g g' : transform_compatible D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_of_real_mul_eq_one (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← real_matrix_cast_mul, e, Matrix.map_one _ ofReal_zero ofReal_one]
theorem finite_family_condition_mul (h : differential_height_family_condition D g) (h' : differential_height_family_condition D g') : differential_height_family_condition D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, L.SurjectiveParabolicLieEndomorphism.mul h.1.2 h'.1.2⟩, fun y m => by
    rw [← mulVec_mulVec]; exact h.2 _ (h'.2 y m)⟩
theorem coordinates_equivariant_of_fixed_point (a : N.ProductFieldAutomorphism D g) (x y : complex_coordinate_condition D.n ℝ) : D.co (g *ᵥ x) (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have u := (product_automorphism_of_real a).1
  have p := automorphism_intertwines_projection a
  have c := L.complexify_mul_vec_1 g x
  generalize g.map ofReal = G at u p c
  have q : ∀ y, G * (1 - D.pm y) = (1 - D.pm (g *ᵥ y)) * G := fun y => by rw [mul_sub, sub_mul, p, mul_one, one_mul]
  have e : D.pm (g *ᵥ y) * D.pm (g *ᵥ x) + (1 - D.pm (g *ᵥ y)) * (1 - D.pm (g *ᵥ x)) =
      G * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) * G⁻¹ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, p, q, mul_assoc _ G, mul_assoc _ G, p, q, ← mul_assoc, ← mul_assoc, ← add_mul,
      mul_nonsing_inv_cancel_right _ _ u]
  rw [IsHypersurfacePresentation.co, IsHypersurfacePresentation.co, e, c, mulVec_mulVec (block_mem_lie_algebra_iff x), ← p, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u,
    mulVec_smul]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
theorem co_self (x : complex_coordinate_condition D.n ℝ) : D.co x x = 0 := by
  have : D.complex_structure_intertwine x *ᵥ block_mem_lie_algebra_iff x = 0 := L.ad_mul_vec_self_1 _
  rw [IsHypersurfacePresentation.co, show D.pm x *ᵥ block_mem_lie_algebra_iff x = 0 by
    rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this]; simp, mulVec_zero, smul_zero]

theorem matrix_ring_of_uniform_valuation (cn : smooth_continuity_condition_2) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) : evaluation_valuation_condition := by
  intro D c y hy
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  obtain ⟨h, h', a, a', u, rfl⟩ : ∃ h h', differential_height_family_condition D h ∧ differential_height_family_condition D h' ∧ h * h' = 1 ∧ y = h *ᵥ D.y₀ := by
    obtain ⟨Y, -, -, e⟩ := (lie_norm_bound _ _ _ D.mem).2.2.2.2.2.1 y hy
    exact ⟨_, _, L.exp_ad_preserves_locus D Y, ((cn D).2.1 _ (L.exp_ad_preserves_locus D Y)).1, mul_nonsing_inv _ (L.exp_ad_preserves_locus D Y).1.1, e⟩
  have u' := mul_eq_one_comm.1 u
  obtain ⟨G, g1, g2⟩ := exists_fraction_of_adjoin_eq c lie_norm_bound lie_matrix_norm_bound exists_bounded_polynomial_coefficients
  have pb := c.op.2.2.2.2
  rw [pb] at g1 g2
  obtain ⟨m0, p0, z⟩ := c.bij.2 _ exists_bounded_polynomial_coefficients
  rw [c.op.2.2.2.1 (z.trans ((co_self _).trans (mulVec_zero _).symm))] at m0 p0
  have nb := (c.op.1.eventually_mem m0).mono c.bij.1
  have ana_103 : ∀ f : intertwining_condition D, AnalyticOnNhd ℂ (fun v => f.1 (h *ᵥ c.pt v)) c.Ω := fun f =>
    (integral_of_derivation_valuation_bounds _).1 (affine_pullback_mem_mul_vec c lie_norm_bound lie_matrix_norm_bound a f.2).1
  obtain ⟨t, ht⟩ : ∃ t : intertwining_condition D →ₐ[ℂ] analytic_function_algebra c.N, ∀ f v, (t f).1 v = f.1 (h *ᵥ c.pt v) :=
    ⟨⟨⟨⟨⟨fun f => ⟨_, ana_103 f 0 m0⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : intertwining_condition D, E.1 = D.automorphy_factor_pow_ne_zero_and_continuous (h'.map ofReal) := ⟨⟨_, automorphy_factor_mem cn _⟩, rfl⟩
  have e1 : ∀ x ∈ D.X, E.1 (h *ᵥ x) * D.automorphy_factor_pow_ne_zero_and_continuous (h.map ofReal) x = 1 := fun x m => by
    rw [hE, ← (automorphy_factor_action cn a m).2, map_of_real_mul_eq_one u', automorphy_factor_one cn m]
  obtain ⟨A, _, _, R, π, mollify_support_and_fderiv, lo, eq, r, sub⟩ := algebraic_coordinates_of_basis c.N
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k f, π.comp t E ^ k * π.comp t f = π (t (E ^ k * f)) := fun k f => by
    rw [← map_pow, ← map_mul]; rfl
  have aeval_ad_mul_vec_eq_zero_descends : ∀ f, R.ev (π.comp t f) = f.1 (h *ᵥ D.y₀) := fun f => (r _).1.trans ((ht f 0).trans (by rw [p0]))
  refine ⟨A, _, _, R, π.comp t, π.comp t E, h.map ofReal * c.B, G * h'.map ofReal, mollify_support_and_fderiv, lo, ?_, ?_,
    (aeval_ad_mul_vec_eq_zero_descends E).trans_ne (left_ne_zero_of_mul_eq_one (e1 _ exists_bounded_polynomial_coefficients)), fun f => ⟨aeval_ad_mul_vec_eq_zero_descends f, ?_⟩, fun k f w hw => ?_, fun g i e => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ c.B, map_of_real_mul_eq_one u', Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.B, g2, ← mul_assoc, automorphism_intertwines_projection a.1, mul_assoc, map_of_real_mul_eq_one u, mul_one]
  · rw [← map_zero π]
    refine (eq _ _).trans ⟨fun s x m => ?_, fun s => nb.mono fun v m => (ht f v).trans (s _ (a.2 _ m.1))⟩
    have := (ana_103 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected m0
      (s.mono fun v e => (ht f v).symm.trans e) (c.bij.2 _ (a'.2 x m)).1
    beta_reduce at this
    rwa [(c.bij.2 _ (a'.2 x m)).2.1, mulVec_mulVec, u, one_mulVec] at this
  · simp only [exists_uniform_valuation_bound_of_is_algebraic]
    rw [show (R.wei_130 fun i => π (t (E ^ k * f i))) = π.mapMatrix (of fun i => Fin.cons (t (E ^ k * f i))
      fun p => exists_continuous_polynomial_divided_difference p (t (E ^ k * f i))) from Matrix.ext fun i j => Fin.cases rfl (fun p => (r _).2 p) j, ← AlgHom.map_det]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ ((ev v).map_det _).symm))
    have s := automorphy_transformation_formula c lie_norm_bound lie_matrix_norm_bound a m.1 (affine_pullback_mem_mul_vec c lie_norm_bound lie_matrix_norm_bound a (E ^ k).2).1 fun i => (f i).2.1
    have s' : exists_auxiliary_polynomial_degree_bound c (fun i x => (E ^ k).1 (h *ᵥ x) * (f i).1 (h *ᵥ x)) (c.pt v) = ((ev v).mapMatrix (of fun i =>
        Fin.cons (t (E ^ k * f i)) fun p => exists_continuous_polynomial_divided_difference p (t (E ^ k * f i)))).det := congrArg det (Matrix.ext fun i j =>
      Fin.cases (ht (E ^ k * f i) v).symm (fun p => congrArg₂ (fun F w => fderiv ℂ F w (Pi.single p 1))
        (funext (ht (E ^ k * f i))).symm m.2) j)
    rw [← s']
    rw [← hw] at s
    change _ = (E.1 (h *ᵥ c.pt v) ^ k) ^ (c.N + 1) * _ at s
    change E.1 (h *ᵥ c.pt v) ^ ((c.N + 1) * k + 1) * w.1 (h *ᵥ c.pt v) = _
    rw [pow_succ, mul_comm _ k, pow_mul, mul_right_comm, ← s, mul_assoc, mul_comm (D.automorphy_factor_pow_ne_zero_and_continuous _ _), e1 _ m.1, mul_one]
  · have b := finite_family_condition_mul (finite_family_condition_mul a' (bounded_relation_complexity_of_section_coordinate i)) a
    have hg : ∀ x, h *ᵥ (h' * exists_positive_trace_ratio g * h) *ᵥ x = aeval_preserves_congruence D g (h *ᵥ x) := fun x => by
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; rfl
    have pair_eq_code_of_equality : (h' * exists_positive_trace_ratio g * h) *ᵥ D.y₀ = D.y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show exists_positive_trace_ratio g *ᵥ h *ᵥ D.y₀ = _ from e, mulVec_mulVec, u', one_mulVec]
    have derivation_coordinate_eq_sum : ∀ x ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous ((h' * exists_positive_trace_ratio g * h).map ofReal) x =
        E.1 (aeval_preserves_congruence D g (h *ᵥ x)) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g) (h *ᵥ x) * D.automorphy_factor_pow_ne_zero_and_continuous (h.map ofReal) x := fun x m => by
      rw [real_matrix_cast_mul, real_matrix_cast_mul, (automorphy_factor_action cn a m).2, (automorphy_factor_action cn (bounded_relation_complexity_of_section_coordinate i) (a.2 x m)).2, hE, map_real_matrix_eq_complex_matrix]; rfl
    rw [show G * h'.map ofReal * intermediate_field_of_polynomial_hypotheses g * (h.map ofReal * c.B) = G * ((h' * exists_positive_trace_ratio g * h).map ofReal * c.B) by
      simp only [real_matrix_cast_mul, map_real_matrix_eq_complex_matrix, Matrix.mul_assoc]]
    generalize h' * exists_positive_trace_ratio g * h = s at b hg pair_eq_code_of_equality derivation_coordinate_eq_sum
    have evaluate_at : c.B * (G * (s.map ofReal * c.B)) = s.map ofReal * c.B := by
      have := automorphism_intertwines_projection b.1 D.y₀
      rw [pair_eq_code_of_equality] at this
      rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← this, Matrix.mul_assoc, pb]
    generalize G * (s.map ofReal * c.B) = T at evaluate_at
    obtain ⟨ψ, s1, s2⟩ := sub T
    refine ⟨ψ, s1, fun k f f' lie_generators_eq_smul => ?_⟩
    rw [exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_valuation_bound_of_is_algebraic, s2, ← map_smul]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ (congrArg (T.det ^ k * ·) (ht _ (T *ᵥ v))).symm))
    obtain ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := c.bij.2 _ (b.2 _ m.1)
    have eva_104 := coordinates_equivariant_of_fixed_point b.1 D.y₀ (c.pt v)
    rw [pair_eq_code_of_equality, ← definable_formula_exists_arrays, ← (c.bij.2 _ m.1).2.2, m.2, mulVec_mulVec, ← evaluate_at, ← mulVec_mulVec] at eva_104
    have deriv_eq_sub_base_value := exists_section_derivative_matrix c lie_norm_bound lie_matrix_norm_bound b m.1 (A := T) (by
      rw [Matrix.mul_assoc, evaluate_at, ← Matrix.mul_assoc, ← automorphism_intertwines_projection b.1, Matrix.mul_assoc])
    rw [derivation_coordinate_eq_sum _ m.1] at deriv_eq_sub_base_value
    rw [← c.op.2.2.2.1 eva_104, bracket_quadratic_form_le, hg]
    change E.1 (h *ᵥ c.pt v) ^ k * f'.1 (h *ᵥ c.pt v) = T.det ^ k * (E.1 (aeval_preserves_congruence D g (h *ᵥ c.pt v)) ^ k * f.1 (aeval_preserves_congruence D g (h *ᵥ c.pt v)))
    rw [lie_generators_eq_smul, weight_submonoid.sq_le_sum_norm_pow_sq, mul_div_assoc', div_eq_iff (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn i (a.2 _ m.1))),
      show E.1 (h *ᵥ c.pt v) = T.det * E.1 (aeval_preserves_congruence D g (h *ᵥ c.pt v)) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g) (h *ᵥ c.pt v) by
        linear_combination T.det * E.1 (aeval_preserves_congruence D g (h *ᵥ c.pt v)) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g) (h *ᵥ c.pt v) * e1 _ m.1 - E.1 (h *ᵥ c.pt v) * deriv_eq_sub_base_value]
    ring

end finite_scale_index.weight_submonoid.Q
