import P.ArithmeticAction_M03990
import P.ExistsMonicDivisionDegreeBound_M94957

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
open Matrix Complex Filter Topology
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at matrix_condition_mul_1 product_automorphism_inv sum_root_multiplicity_eq_degree)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients exists_chart_for_parameter_fiber E automorphy_factor_cocycle orbit_approximation)
open finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5 (polynomial_expression_bound_map_of_monomials)
variable {D : IsHypersurfacePresentation} {x y y' : complex_coordinate_condition D.n ℝ} {ξ η Z : complex_coordinate_condition D.n ℂ} {G : transform_compatible D.n ℂ} {f : differential_generation_condition D} {k : ℕ} {φ : complex_coordinate_condition D.n ℂ → ℂ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a b K P P' Q Q' g g' M : Matrix κ κ ℂ}
theorem exi_200 (c : b * a = a * b) (h0 : b ^ 3 = 0) (h1 : (a + b) ^ 3 = 0) (h2 : (a - b) ^ 3 = 0) : a * (a * b) = 0 := by
  have c' : ∀ X, b * (a * X) = a * (b * X) := fun X => by rw [← mul_assoc, c, mul_assoc]
  simp only [pow_three, mul_add, add_mul, mul_sub, sub_mul, c, c'] at h0 h1 h2
  linear_combination (norm := module) (6 : ℂ)⁻¹ • h1 - (6 : ℂ)⁻¹ • h2 - (3 : ℂ)⁻¹ • h0
theorem exists_dual_coordinate_expansion (u : K.det ≠ 0) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  exact ⟨fun h => N.AnalyticDerivatives.matrix_mul_left_cancel_of_det_ne_zero u (by rw [← e2, ← e1, h]), fun h => transpose_injective (N.AnalyticDerivatives.mul_right_cancel_of_regular u (by rw [e2, e1, h]))⟩
theorem theta_integer_translation (h : orbit_approximation P Q g) (k : P * (M * P) = M * P) : (Q * (g * M * g⁻¹)).trace = (P * M).trace := by
  have e : g * M * g⁻¹ * Q = g * P * (M * P) * g⁻¹ * Q := by
    rw [mul_assoc g P, k, mul_assoc _ g⁻¹, mul_assoc _ g⁻¹, ← mul_assoc g, mul_assoc _ P, h.b]
  rw [trace_mul_comm, e, trace_mul_comm, ← mul_assoc, ← mul_assoc Q, h.a, trace_mul_comm, mul_assoc g,
    nonsing_inv_mul_cancel_left _ _ h.u, k, trace_mul_comm]
end
theorem transpose_pairing_intertwines (y : complex_coordinate_condition D.n ℝ) : (D.exi_101 y)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * D.pm y := by
  have := congrArg transpose (N.AnalyticDerivatives.quadratic_projection_adjoint (block_mem_lie_algebra_iff y))
  rw [transpose_mul, transpose_mul, transpose_transpose, L.scaled_mul_mem_filtration_transpose] at this
  exact this.symm
theorem adjoint_intertwining_3 (hy : y ∈ D.X) (h : D.pm y *ᵥ Z = 0) : D.exi_101 y * (ad D.L ℂ Z * D.exi_101 y) = ad D.L ℂ Z * D.exi_101 y :=
  (exists_dual_coordinate_expansion (L.killing_det_ne_zero D.mem) (transpose_pairing_intertwines y) (transpose_pairing_intertwines y) ((L.transpose_ad_mul_eq_neg_mul_ad Z).trans (mul_neg _ _).symm)).2 (by
    rw [mul_neg, neg_mul]
    exact congrArg _ (N.AnalyticDerivatives.ad_commutes_reduction (N.AnalyticDerivatives.mem_of_coordinate_extension hy) h))
theorem projection_mul_transport_absorb (σ : ℂ →+* ℂ) (a : ProductFieldAutomorphism D G) (m : orbit_approximation ((D.exi_101 y).map σ) (D.exi_101 y') G) :
    (D.pm y).map σ * G⁻¹ * D.pm y' = (D.pm y).map σ * G⁻¹ ∧ D.pm y' * G * (D.pm y).map σ = D.pm y' * G := by
  have s : (scaled_mul_mem_filtration D.L ℂ).map σ = scaled_mul_mem_filtration D.L ℂ := Matrix.ext fun _ _ => map_intCast σ _
  have p : ((D.exi_101 y).map σ)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * (D.pm y).map σ := by
    rw [← s, ← Matrix.map_mul, ← transpose_pairing_intertwines, Matrix.map_mul]; rfl
  have u := mul_nonsing_inv _ a.1
  have k : ∀ g g' : transform_compatible D.n ℂ, ProductFieldAutomorphism D g → g * g' = 1 → gᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * g' := fun g g' a e =>
    ((congrArg (· * g') (N.AnalyticDerivatives.automorphism_preserves_form a)).symm.trans (by rw [mul_assoc, e, mul_one])).symm
  exact ⟨(exists_dual_coordinate_expansion (L.killing_det_ne_zero D.mem) p (transpose_pairing_intertwines y') (k _ _ a u)).1 m.a,
    (exists_dual_coordinate_expansion (L.killing_det_ne_zero D.mem) (transpose_pairing_intertwines y') p (k _ _ (product_automorphism_inv a u) (nonsing_inv_mul _ a.1))).1 m.b⟩
theorem exists_quartic_duplication_matrix (σ : ℂ →+* ℂ) (hy : y ∈ D.X) (a : ProductFieldAutomorphism D G) (m : orbit_approximation ((D.exi_101 y).map σ) (D.exi_101 y') G) (Z : complex_coordinate_condition D.n ℂ) :
    (D.pm y *ᵥ Z = 0 ↔ D.pm y' *ᵥ G *ᵥ (σ ∘ Z) = 0) ∧
      (D.pm y *ᵥ Z = 0 → σ (D.exi_101 y * ad D.L ℂ Z).trace = (D.exi_101 y' * ad D.L ℂ (G *ᵥ (σ ∘ Z))).trace) := by
  obtain ⟨d1, d2⟩ := projection_mul_transport_absorb σ a m
  refine ⟨⟨fun h => ?_, fun h => funext fun i => σ.injective ?_⟩, fun h => ?_⟩
  · rw [mulVec_mulVec, ← d2, ← mulVec_mulVec, map_mul_vec_comp_eq_comp_mul_vec, h]
    exact (congrArg _ (funext fun _ => map_zero σ)).trans (mulVec_zero _)
  · have := congrArg (· *ᵥ G *ᵥ (σ ∘ Z)) d1
    simp only [← mulVec_mulVec, h, mulVec_zero] at this
    rw [mulVec_mulVec _ G⁻¹, nonsing_inv_mul _ a.1, one_mulVec, map_mul_vec_comp_eq_comp_mul_vec] at this
    exact (congrFun this i).symm.trans (map_zero σ).symm
  · rw [← mul_nonsing_inv_cancel_right G (ad D.L ℂ (G *ᵥ _)) a.1, ← a.2, map_matrix_ad,
      theta_integer_translation m (by rw [← Matrix.map_mul, ← Matrix.map_mul, adjoint_intertwining_3 hy h]), ← Matrix.map_mul]
    exact map_sum σ _ _
theorem valuation_eval_degree_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u j : F → ℂ} {p : F} (hu : DifferentiableAt ℂ u p)
    (hj : DifferentiableAt ℂ j p) (n : j p ≠ 0) (W : F) :
    fderiv ℂ (fun q => u q / j q ^ k) p W = (fderiv ℂ u p W - k * (fderiv ℂ j p W / j p) * u p) / j p ^ k := by
  have := (hu.hasFDerivAt.mul (((hasDerivAt_pow k (j p)).inv (pow_ne_zero k n)).comp_hasFDerivAt p hj.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun this W).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, Pi.inv_apply]
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

variable (D) in
def local_component_lifting : complex_coordinate_condition D.n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (D.exi_101 D.y₀) ∘ₗ L.matrix_to_derivation_polynomial D.L ℂ)
variable (K : ScaledLaurentMonomialData D)
def exists_bounded_projective_scaling : complex_coordinate_condition D.n ℂ →L[ℂ] Fin K.N → ℂ := LinearMap.toContinuousLinearMap K.A.mulVecLin
theorem analytic_transform_apply (z : ℂ × complex_coordinate_condition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    K.V z p = (p.1 * (z.1 - local_component_lifting D (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)), exists_bounded_projective_scaling K (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)) := rfl
theorem projection_fixes_basis_image (v : Fin K.N → ℂ) : D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := by rw [mulVec_mulVec, K.op.2.2.2.2]
theorem mul_vec_projective_scaling (Z : complex_coordinate_condition D.n ℂ) : K.B *ᵥ exists_bounded_projective_scaling K Z = D.pm D.y₀ *ᵥ Z := (mulVec_mulVec _ _ _).trans (by rw [K.norm_bound_operator_action.2])
theorem left_inverse_mul_vec (v : Fin K.N → ℂ) : exists_bounded_projective_scaling K (K.B *ᵥ v) = v := (mulVec_mulVec v K.A K.B).trans (by rw [K.norm_bound_operator_action.1, one_mulVec])
theorem scaling_eq_zero_of_mul_vec_eq_zero (h : D.pm D.y₀ *ᵥ Z = 0) : exists_bounded_projective_scaling K Z = 0 := by rw [← left_inverse_mul_vec K (exists_bounded_projective_scaling K Z), mul_vec_projective_scaling, h, map_zero]
theorem polynomial_family_relation_of_det_bound (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.pm D.y₀ *ᵥ (-ξ) = -ξ := by rw [mulVec_neg, h]
omit K in
theorem fraction_field_polynomial_transport (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : ad D.L ℂ ξ *ᵥ η = 0 := by
  rw [← k, mulVec_mulVec]
  exact (congrArg (· *ᵥ η) (N.AnalyticDerivatives.ad_mul_projection_eq_zero (N.AnalyticDerivatives.mem_of_coordinate_extension exists_bounded_polynomial_coefficients) h)).trans (zero_mulVec _)
theorem analytic_at_potential (z : ℂ × complex_coordinate_condition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (K.V z) p :=
  have b : AnalyticAt ℂ (fun q : ℂ × (Fin K.N → ℂ) => D.e2 (-(K.B *ᵥ q.2)) *ᵥ z.2) p :=
    analytic_germ_iff_analytic_at.1 ((local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 ((polynomial_expression_bound_map_of_monomials K.B.mulVecLin _).comp analyticAt_snd)).exi_106).aeval_preserves_congruence (local_section_family_1.const _))
  (analyticAt_fst.mul (analyticAt_const.sub (((local_component_lifting D).analyticAt _).comp b))).prod (((exists_bounded_projective_scaling K).analyticAt _).comp b)
theorem pairing_apply_matrix_vector (a : ℂ) (v : Fin K.N → ℂ) (p : ℂ × (Fin K.N → ℂ)) : K.V (a, K.B *ᵥ v) p = (p.1 * a, v) := by
  rw [analytic_transform_apply, shear_fixes_projected_vector (polynomial_family_relation_of_det_bound (projection_fixes_basis_image K _)) (projection_fixes_basis_image K _), left_inverse_mul_vec, show local_component_lifting D (K.B *ᵥ v) = 0 from
    (congrArg trace (annihilator_mul_ad_eq_zero (projection_fixes_basis_image K v))).trans (trace_zero _ _), sub_zero]
theorem derivative_weighted_pullback (z : ℂ × complex_coordinate_condition D.n ℂ) (s : ℂ) {v : Fin K.N → ℂ} (h : DifferentiableAt ℂ (fun v => f (K.pt v)) v) :
    exists_monic_division_degree_bound K.V z (K.hat k f) (s, v) = s ^ k * (k * z.1 * f (K.pt v) + (fderiv ℂ (fun v => f (K.pt v)) v
      (exists_bounded_projective_scaling K (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2)) - k * local_component_lifting D (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2) * f (K.pt v))) := by
  have := (((hasDerivAt_pow k s).comp_hasFDerivAt (s, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (s, v)))).mul
    (h.hasFDerivAt.comp (s, v) (hasFDerivAt_snd (𝕜 := ℂ) (p := (s, v))))).fderiv
  refine (DFunLike.congr_fun this _).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, analytic_transform_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    ring
theorem chart_derivative_formula_1 (hy : y ∈ D.X) (h : DifferentiableAt ℂ (fun v => f (K.pt v)) (K.cd y)) : K.scaled_product_le k Z f y =
    fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (exists_bounded_projective_scaling K (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z)) -
      k * local_component_lifting D (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z) * f y := by
  rw [ScaledLaurentMonomialData.scaled_product_le, derivative_weighted_pullback K _ _ h, (K.bij.2 y hy).2.1]; simp
theorem tendsto_chart_inverse (hy : y ∈ D.X) : Tendsto K.pt (𝓝 (K.cd y)) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
  ⟨(K.ana_103.1 _ (K.bij.2 y hy).1).continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 (K.bij.2 y hy).2.1)),
    (K.op.1.eventually_mem (K.bij.2 y hy).1).mono fun v h => (K.bij.1 v h).1⟩
theorem SubmoduleLimitModel.field_range_le_of_ratios_generate (h : SubmoduleLimitModel φ f y) (hy : y ∈ D.X) : (fun v => f (K.pt v)) =ᶠ[𝓝 (K.cd y)] fun v => φ (K.B *ᵥ v) := by
  filter_upwards [(tendsto_chart_inverse K hy).eventually h.2, K.op.1.eventually_mem (K.bij.2 y hy).1] with v a b
  rw [a, ← (K.bij.2 _ (K.bij.1 v b).1).2.2, (K.bij.1 v b).2]
theorem analytic_at_iff_chart (hy : y ∈ D.X) : analytic_at_point D f y ↔ AnalyticAt ℂ (fun v => f (K.pt v)) (K.cd y) :=
  have e : ∀ x ∈ D.X, exists_bounded_projective_scaling K (D.co D.y₀ x) = K.cd x := fun x h => by rw [← (K.bij.2 x h).2.2, left_inverse_mul_vec]
  ⟨fun ⟨_, h⟩ => (h.1.comp_of_eq (polynomial_expression_bound_map_of_monomials K.B.mulVecLin _) (K.bij.2 y hy).2.2).congr (SubmoduleLimitModel.field_range_le_of_ratios_generate K h hy).symm,
    fun h => ⟨_, h.comp_of_eq ((exists_bounded_projective_scaling K).analyticAt _) (e y hy), eventually_nhdsWithin_of_forall fun x hx =>
      congrArg f ((congrArg K.pt (e x hx)).trans (K.bij.2 x hx).2.1).symm⟩⟩
theorem analytic_at_hat (hy : y ∈ D.X) (h : analytic_at_point D f y) (s : ℂ) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((analytic_at_iff_chart K hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem analytic_of_hat_analytic (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : AnalyticAt ℂ (K.hat k f) (s, K.cd y)) : analytic_at_point D f y :=
  (analytic_at_iff_chart K hy).2 ((analyticAt_const.mul (h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).congr
    (.of_forall fun v => inv_mul_cancel_left₀ (pow_ne_zero k n) (f (K.pt v))))
theorem hat_derivative_eventually_eq (hy : y ∈ D.X) (h : analytic_at_point D f y) (s : ℂ) (z : ℂ × complex_coordinate_condition D.n ℂ) :
    exists_monic_division_degree_bound K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * z.1) • f + K.scaled_product_le k z.2 f) := by
  filter_upwards [continuousAt_snd.tendsto.eventually (((analytic_at_iff_chart K hy).1 h).eventually_analyticAt.and
    (K.op.1.eventually_mem (K.bij.2 y hy).1))] with q ⟨a, b⟩
  obtain ⟨m, e⟩ := K.bij.1 _ b
  rw [ScaledLaurentMonomialData.hat, Pi.add_apply, chart_derivative_formula_1 K m (e.symm ▸ a.differentiableAt), e]
  exact derivative_weighted_pullback K z q.1 a.differentiableAt
theorem star_matrix_inverse_identities : D.exi_101 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.norm_bound_operator_action.2.symm).trans (Matrix.map_mul (f := starRingEnd ℂ))),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (·.map (starRingEnd ℂ)) K.norm_bound_operator_action.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, N.AnalyticDerivatives.ad_of_real, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub, conj_I,
    conj_ofReal, map_inv₀, map_ofNat]
  ring
theorem det_mul_coordinate_product_eq_one (G : transform_compatible D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : D.automorphy_factor_pow_ne_zero_and_continuous G y = (K.A.map star * G * E D y * K.B.map star).det := by
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, (star_matrix_inverse_identities K).1, show ∀ (A : Matrix (Fin K.N) _ ℂ) (B : Matrix _ (Fin K.N) ℂ), B * A * G * E D y * (B * A) + (1 - B * A) =
    1 + B * ((A * G * E D y * B - 1) * A) from fun A B => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      abel, det_one_add_mul_comm, Matrix.mul_assoc (_ - 1), (star_matrix_inverse_identities K).2, mul_one, add_sub_cancel]
theorem scaled_product_mem_pullback (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (h : f ∈ D.affine_pullback_mem) : K.scaled_product_le k Z f ∈ D.affine_pullback_mem := by
  obtain ⟨𝓗, m, d, c, a⟩ := dyadic_quadratic_valuation_bound D K.toHomogeneousConePresentation
  have cg : ∀ f f' : differential_generation_condition D, f ∈ D.affine_pullback_mem → (∀ y ∈ D.X, f' y = f y) → f' ∈ D.affine_pullback_mem := fun f f' ⟨⟨φ, a, b⟩, C, k, c⟩ e =>
    ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
  have F : (fun v => f (K.pt v)) ∈ 𝓗 := (m _).2 (cg _ _ h fun y hy => congrArg f (K.bij.2 y hy).2.1)
  have b : local_section_family_1 𝓗 fun v => D.e2 (-(K.B *ᵥ v)) *ᵥ Z := (local_section_family_1.e2 (local_section_family_1.exi_106 (v := fun v => K.B *ᵥ v) fun i =>
    sum_root_multiplicity_eq_degree (fun j => 𝓗.algebraMap_mem (K.B i j)) c)).aeval_preserves_congruence (local_section_family_1.const _)
  have l : ∀ (v : Fin K.N → ℂ), v = ∑ i, v i • Pi.single i (1 : ℂ) := fun v => by ext j; simp [Pi.single_apply]
  refine cg _ _ ((m _).1 (sub_mem (sum_root_multiplicity_eq_degree (f := fun i v => exists_bounded_projective_scaling K (D.e2 (-(K.B *ᵥ v)) *ᵥ Z) i)
    (fun i => sum_root_multiplicity_eq_degree (fun j => 𝓗.algebraMap_mem (K.A i j)) b) fun i => d _ F (Pi.single i 1)) (mul_mem (mul_mem
      (𝓗.algebraMap_mem k) (sum_root_multiplicity_eq_degree b fun i => 𝓗.algebraMap_mem (local_component_lifting D (Pi.single i 1)))) F))) fun y hy => ?_
  rw [chart_derivative_formula_1 K hy ((a f).1 h.1 _ (K.bij.2 y hy).1).differentiableAt, l (exists_bounded_projective_scaling K _), map_sum, congrArg (local_component_lifting D) (is_transcendence_basis_sum_elim _), map_sum]
  simp [(K.bij.2 y hy).2.1]

variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
include weighted_projectors_mul_inverse
theorem aeval_zero_of_universal_vanishing (h : D.pm D.y₀ *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((weighted_projectors_mul_inverse D).2.2 _ exists_bounded_polynomial_coefficients).2.1 _ h
theorem local_component_bracket_formula (z : ℂ × complex_coordinate_condition D.n ℂ) (p q : ℂ × (Fin K.N → ℂ)) {b : complex_coordinate_condition D.n ℂ} (hb : D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2 = b) :
    fderiv ℂ (K.V z) p q = (q.1 * (z.1 - local_component_lifting D b) + p.1 * local_component_lifting D (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b),
      -exists_bounded_projective_scaling K (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b)) := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.ad_mul_vec_eq_commutator, fraction_field_polynomial_transport (projection_fixes_basis_image K _) (projection_fixes_basis_image K _), L.ad_zero_2]
  have t := exi_200 c (aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)) (by rw [← L.ad_add_3, ← mulVec_add, aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)])
    (by rw [← L.ad_sub_1, ← mulVec_sub, aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (projection_fixes_basis_image K _)])
  obtain ⟨w, hw⟩ : ∃ w, ∀ s : ℂ, D.e2 (-(K.B *ᵥ (p.2 + s • q.2))) *ᵥ z.2 = b + s • (s • w - ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b) := by
    refine ⟨((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2) *ᵥ z.2, fun s => ?_⟩
    rw [← hb, mulVec_mulVec z.2, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec, ← add_mulVec]
    congr 1
    simp only [IsHypersurfacePresentation.e2, mulVec_add, mulVec_smul, L.ad_neg_2, L.ad_add_3, L.ad_smul_of_comm_ring, sq, mul_neg, neg_mul, neg_neg, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, c, analytic_on_complex_ball.P.mul_assoc_of_mul_eq c, mul_assoc, t]
    module
  generalize ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b = r at hw ⊢
  refine (N.AnalyticDerivatives.fderiv_block_component (c := K.V z p) (ψ := fun s => (q.1 * (z.1 - local_component_lifting D (b + s • (s • w - r))) - p.1 * local_component_lifting D (s • w - r),
    exists_bounded_projective_scaling K (s • w - r))) (analytic_at_potential K z p).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [analytic_transform_apply, analytic_transform_apply, Prod.snd_add, Prod.smul_snd, hw, hb]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
  ring
theorem lie_bracket_eq_neg_ad (u z : ℂ × complex_coordinate_condition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    VectorField.lieBracket ℂ (K.V u) (K.V z) p = -K.V (0, ad D.L ℂ u.2 *ᵥ z.2) p := by
  have a := (weighted_projectors_mul_inverse D).1 _ (aeval_zero_of_universal_vanishing weighted_projectors_mul_inverse (polynomial_family_relation_of_det_bound (projection_fixes_basis_image K p.2)))
  rw [VectorField.lieBracket, local_component_bracket_formula K weighted_projectors_mul_inverse z p _ rfl, local_component_bracket_formula K weighted_projectors_mul_inverse u p _ rfl, analytic_transform_apply, analytic_transform_apply, analytic_transform_apply, L.SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion a.2]
  generalize D.e2 _ *ᵥ u.2 = a
  generalize D.e2 _ *ᵥ z.2 = b
  have q : ∀ a, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ a = D.pm D.y₀ *ᵥ a := fun a => by rw [← mul_vec_projective_scaling K a, projection_fixes_basis_image]
  have z : ∀ a, D.pm D.y₀ *ᵥ (a - D.pm D.y₀ *ᵥ a) = 0 := fun a => by rw [mulVec_sub, q, sub_self]
  have e : ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b) + ad D.L ℂ (D.pm D.y₀ *ᵥ a) *ᵥ b -
      ad D.L ℂ (D.pm D.y₀ *ᵥ b) *ᵥ a := by
    rw [L.ad_sub_1, sub_mulVec, mulVec_sub, mulVec_sub, fraction_field_polynomial_transport (q a) (q b), L.ad_mul_vec_eq_neg_swap a (_ *ᵥ b)]
    abel
  have e1 : exists_bounded_projective_scaling K (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := scaling_eq_zero_of_mul_vec_eq_zero K (by
    rw [mulVec_mulVec, ← show D.pm D.y₀ * _ * D.pm D.y₀ = D.pm D.y₀ * _ from N.AnalyticDerivatives.ad_commutes_reduction (N.AnalyticDerivatives.mem_of_coordinate_extension exists_bounded_polynomial_coefficients) (z a),
      ← mulVec_mulVec, z, mulVec_zero])
  have e2 : local_component_lifting D (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := by
    have k : ∀ A B : transform_compatible D.n ℂ, D.exi_101 D.y₀ * (B * D.exi_101 D.y₀) = B * D.exi_101 D.y₀ →
        (D.exi_101 D.y₀ * (A * B)).trace = (A * D.exi_101 D.y₀ * (B * D.exi_101 D.y₀)).trace := fun A B h => by
      rw [trace_mul_comm, mul_assoc, mul_assoc, h]
    show (D.exi_101 D.y₀ * ad D.L ℂ _).trace = 0
    rw [L.ad_mul_vec_eq_commutator, mul_sub, trace_sub, k _ _ (adjoint_intertwining_3 exists_bounded_polynomial_coefficients (z a)), k _ _ (adjoint_intertwining_3 exists_bounded_polynomial_coefficients (z b)), trace_mul_comm, sub_self]
  simp only [mul_vec_projective_scaling]
  rw [e, map_sub, map_add, map_sub, map_add, e1, e2]
  exact Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring) (by simp only [Prod.snd_sub, Prod.snd_neg]; abel)

variable (ch : analytic_matrix_condition_17)
include ch
theorem local_lift_eq_coordinate (hy : y ∈ D.X) : local_component_lifting D (D.e2 (-D.co D.y₀ y) *ᵥ Z) = la D Z (D.co D.y₀ y) := by
  have i := eval_inv_1 ch hy
  show (D.exi_101 D.y₀ * ad D.L ℂ _).trace = _
  rw [L.SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (product_automorphism_inv (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).1 (mul_eq_one_comm.1 i)).2 i, ← mul_assoc, ← mul_assoc,
    analytic_on_complex_ball.P.bounded_aeval_int exists_bounded_polynomial_coefficients (polynomial_family_relation_of_det_bound (eventually_distance_bound_of_rationality ch hy)), la, ← mul_assoc, trace_mul_comm _ (D.exi_101 D.y₀), ← mul_assoc, ← mul_assoc, analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients]
theorem scaled_product_eq_local_expression (hy : y ∈ D.X) (h : SubmoduleLimitModel φ f y) : K.scaled_product_le k Z f y = T D k Z φ (D.co D.y₀ y) := by
  have e := (K.bij.2 y hy).2.2
  have d := (e ▸ h.1.differentiableAt.hasFDerivAt :).comp (K.cd y)
    (LinearMap.toContinuousLinearMap K.B.mulVecLin).hasFDerivAt
  rw [chart_derivative_formula_1 K hy ((analytic_at_iff_chart K hy).1 ⟨_, h⟩).differentiableAt, (h.field_range_le_of_ratios_generate K hy).fderiv_eq, T, V, ← mul_vec_projective_scaling K, ← local_lift_eq_coordinate weighted_projectors_mul_inverse ch hy,
    h.self hy, ← e]
  exact congrArg (· - _) (DFunLike.congr_fun d.fderiv _)
omit K in
theorem complex_differentiable_iff_antilinear_zero (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) : arithmetic_dedekind_domain_condition := fun D K => by
  refine ⟨analytic_at_potential K, fun p => ⟨⟨fun u z => ?_, fun c z => ?_⟩, fun v => (pairing_apply_matrix_vector K 0 v p).trans (by rw [mul_zero])⟩,
    fun u z p F a => ?_, fun _ _ _ => scaled_product_mem_pullback K dyadic_quadratic_valuation_bound, fun y hy => ⟨fun g => det_mul_coordinate_product_eq_one K g y, fun s => ⟨fun Z h => ?_,
      fun k f => ⟨fun n => ⟨fun h => analytic_at_hat K hy h s, analytic_of_hat_analytic K hy n⟩, fun h => hat_derivative_eventually_eq K hy h s⟩⟩⟩⟩
  · simp only [analytic_transform_apply, Prod.fst_add, Prod.snd_add, mulVec_add, map_add, Prod.mk_add_mk]
    exact Prod.ext (by ring) rfl
  · simp only [analytic_transform_apply, Prod.smul_fst, Prod.smul_snd, mulVec_smul, map_smul, Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) rfl
  · refine (VectorField.fderiv_apply_lieBracket a.contDiffAt le_top (analytic_at_potential K z p).differentiableAt
      (analytic_at_potential K u p).differentiableAt).symm.trans ?_
    rw [lie_bracket_eq_neg_ad K weighted_projectors_mul_inverse, map_neg]; rfl
  · obtain ⟨c1, c2⟩ := exists_quartic_duplication_matrix (RingHom.id ℂ) exists_bounded_polynomial_coefficients (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).1 (analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy) (D.e2 (-D.co D.y₀ y) *ᵥ Z)
    rw [show E D y *ᵥ (RingHom.id ℂ ∘ (D.e2 (-D.co D.y₀ y) *ᵥ Z)) = Z from (mulVec_mulVec Z (E D y) (D.e2 (-D.co D.y₀ y))).trans (by
      rw [mul_eq_one_comm.1 (eval_inv_1 ch hy), one_mulVec])] at c1 c2
    rw [analytic_transform_apply, analytic_transform_apply, (K.bij.2 y hy).2.2, scaling_eq_zero_of_mul_vec_eq_zero K (c1.2 h), ← c2 (c1.2 h), mulVec_zero, map_zero, map_zero, sub_zero, zero_sub]
    rfl
omit ch K in
theorem fiber_sum_eq_sum_indicator (hy : y ∈ D.X) (a : ProductFieldAutomorphism D G) (t : real_pair_transform_condition D G y y') : aeval_preserves_congruence D G y = y' :=
  (((weighted_projectors_mul_inverse D).2.2 _ hy).2.2.2 _ _ a t).1 _ (Classical.epsilon_spec ⟨y', t⟩)
omit K in
theorem complex_of_rooted_direction_system (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) : theta_relations_field_condition := fun D K G a y hy y' t => by
  have t1 : Tendsto (fun b : transform_compatible D.n ℂ × complex_coordinate_condition D.n ℝ => b.1 * E D b.2) (𝓝 G ×ˢ 𝓝[D.X] y) (𝓝 (G * E D y)) :=
    tendsto_fst.mul (((local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 analyticAt_id)).ana_103.continuousAt.tendsto.comp (tendsto_coordinate_within_domain ch hy)).comp tendsto_snd)
  refine ⟨fiber_sum_eq_sum_indicator weighted_projectors_mul_inverse hy a t, fun O hO => ?_, ?_, fun k f ⟨φ, h⟩ => ?_⟩
  · obtain ⟨Ψ, -, -, q⟩ := theta_bound_of_reduced_periods ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap (matrix_condition_mul_1 a (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).1) ((separable_extension_valuation_aux ch weighted_projectors_mul_inverse hy a).1 t)
    filter_upwards [t1.eventually (q O hO), tendsto_snd.eventually eventually_mem_nhdsWithin] with b r m a'
    obtain ⟨z, o, s, -⟩ := r (matrix_condition_mul_1 a' (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse m).1)
    rw [← separable_extension_valuation_aux ch weighted_projectors_mul_inverse m a'] at s
    rw [fiber_sum_eq_sum_indicator weighted_projectors_mul_inverse m a' s]
    exact ⟨s, o⟩
  · have c : Continuous fun M : transform_compatible D.n ℂ => D.automorphy_factor_pow_ne_zero_and_continuous M D.y₀ := ((((continuous_const.mul continuous_id).mul continuous_const).mul
      continuous_const).add continuous_const).matrix_det
    rw [automorphy_factor_at_base]
    exact ((c.tendsto _).comp t1).congr fun b => (automorphy_factor_at_base _ _).symm
  obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := arithmeticAction_1 ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap hy a t
  have e : ψ (D.co D.y₀ y) = D.co D.y₀ y' := by
    obtain ⟨z, -, s, e⟩ := (p2 _ univ_mem).self_of_nhdsWithin hy
    rw [← e, ← fiber_sum_eq_sum_indicator weighted_projectors_mul_inverse hy a s, fiber_sum_eq_sum_indicator weighted_projectors_mul_inverse hy a t]
  have j := analytic_at_automorphy_factor_1 (p := D.co D.y₀ y) ((theta_conjugation_relation.const G).mul (local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 analyticAt_id))) D.y₀
  have n := automorphy_factor_ne_zero_3 ch weighted_projectors_mul_inverse hy a t
  have n' := (automorphy_factor_at_base G y).symm.trans_ne n
  have u := h.1.comp_of_eq p1 e
  have R : SubmoduleLimitModel (fun ξ => φ (ψ ξ) / D.automorphy_factor_pow_ne_zero_and_continuous (G * D.e2 ξ) D.y₀ ^ k) (exists_homogeneous_block_restriction D G k f) y := ⟨u.div (j.pow k) (pow_ne_zero k n'), by
    filter_upwards [p2 _ h.2, self_mem_nhdsWithin] with x ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ hx
    rw [exists_homogeneous_block_restriction, fiber_sum_eq_sum_indicator weighted_projectors_mul_inverse hx a determinant_product_equations_of_fintype, ← unit_equation_ratio_height_le, ← automorphy_factor_at_base]
    exact congrArg (· / _) map_zeta_ratio_inv_action⟩
  refine ⟨⟨_, R⟩, fun Z => ?_⟩
  have d : fderiv ℂ (fun ξ => φ (ψ ξ)) (D.co D.y₀ y) (V D Z (D.co D.y₀ y)) =
      fderiv ℂ φ (D.co D.y₀ y') (V D (G *ᵥ Z) (D.co D.y₀ y')) := by
    rw [← (projection_eq_of_bracket_eq_zero Z).1, ← e]
    exact DFunLike.congr_fun (fderiv_comp _ ((congrArg (DifferentiableAt ℂ φ) e).mpr h.1.differentiableAt) p1.differentiableAt) _
  rw [scaled_product_eq_local_expression K weighted_projectors_mul_inverse ch hy R, exists_homogeneous_block_restriction, fiber_sum_eq_sum_indicator weighted_projectors_mul_inverse hy a t, scaled_product_eq_local_expression K weighted_projectors_mul_inverse ch t.1 h, T, T, valuation_eval_degree_bound (u := fun ξ => φ (ψ ξ))
    (j := fun ξ => D.automorphy_factor_pow_ne_zero_and_continuous (G * D.e2 ξ) D.y₀) u.differentiableAt j.differentiableAt n', d, (projection_eq_of_bracket_eq_zero Z).2, ← automorphy_factor_at_base, e,
    mul_div_cancel_right₀ _ n]
  ring

end finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
