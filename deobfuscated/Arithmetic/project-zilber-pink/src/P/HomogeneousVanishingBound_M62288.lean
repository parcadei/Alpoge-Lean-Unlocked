import P.OrthogonalTripotentDecomposition_M23159
import P.ExistsSectionDerivativeMatrix_M71544

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.integer_exponent_data.G
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul coordinate_delta_identity)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)

def exists_continuous_polynomial_divided_difference {a b : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) : R := if h : b = a then (M.submatrix (Fin.cast h) id).det else 0
theorem comparison_matrix_idempotent {a : ℕ} (M : transform_compatible a ℂ) : exists_continuous_polynomial_divided_difference M = M.det := dif_pos rfl
theorem directional_eval_mul_1 {a b c : ℕ} (h : a = b) (h' : b = c) (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    exists_continuous_polynomial_divided_difference (M * N) = exists_continuous_polynomial_divided_difference M * exists_continuous_polynomial_divided_difference N := by subst h h'; simp only [comparison_matrix_idempotent, det_mul]
theorem det_cons_reindex {a b : ℕ} (e : b + 1 = a + 1) (x : Fin (a + 1) → ℂ) (P : Fin (a + 1) → Fin b → ℂ) (M : Matrix (Fin b) (Fin a) ℂ) :
    (of fun i => Fin.cons (x i) (P i ᵥ* M) : transform_compatible (a + 1) ℂ).det =
      (of fun i => Fin.cons (x (Fin.cast e i)) (P (Fin.cast e i)) : transform_compatible (b + 1) ℂ).det * exists_continuous_polynomial_divided_difference M := by
  obtain rfl := Nat.succ.inj e
  rw [comparison_matrix_idempotent, ← one_mul M.det, ← coordinate_delta_identity 1 0, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [eval_sum_elim_eq_algebra_map_mul, Matrix.mul_apply, Fin.sum_univ_succ]) fun p => by
    simp [eval_sum_elim_eq_algebra_map_mul, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct])
theorem hom_100 {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℂ} {N : Matrix (Fin b) (Fin a) ℂ} (h : M * N = 1) : a ≤ b := by
  simpa [h] using (rank_mul_le_left M N).trans M.rank_le_width
variable {D D' E : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) (c' : HomogeneousConePresentation D') (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : complex_coordinate_condition D.n ℝ}
theorem action_iff_mul_action (β : Matrix (Fin E.n) (Fin D'.n) ℚ) : trdeg_of_independent_coordinate_polynomials (β * α) y = trdeg_of_independent_coordinate_polynomials β (trdeg_of_independent_coordinate_polynomials α y) :=
  (congrArg (· *ᵥ y) (L.matrix_transform_mul_1 β α)).trans (mulVec_mulVec _ _ _).symm
theorem trace_one_ne_zero_of_finite_extension : trdeg_of_independent_coordinate_polynomials (D' := D) 1 y = y := (congrArg (· *ᵥ y) L.trace_ratio_one).trans (one_mulVec y)
theorem hom_one_coeff : D.Hom D 1 := ⟨by simp, fun _ h => (trace_one_ne_zero_of_finite_extension (D := D)).symm.subst (motive := (· ∈ D.X)) h⟩
def coordinate_relation_set (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : complex_coordinate_condition D.n ℝ) : Matrix (Fin c'.N) (Fin c.N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun v => c'.cd (trdeg_of_independent_coordinate_polynomials α (c.pt v))) (c.cd y)).toLinearMap
theorem transition_eq_matrix_of_linear (c₁ : HomogeneousConePresentation D) {F : (Fin c.N → ℂ) →ₗ[ℂ] Fin c₁.N → ℂ} (e : ∀ v ∈ c.Ω, c₁.cd (c.pt v) = F v) (h : y ∈ D.X) :
    coordinate_relation_set c c₁ 1 y = LinearMap.toMatrix' F := congrArg (fun A => LinearMap.toMatrix' A.toLinearMap) (F.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      ((c.op.1.eventually_mem (c.bij.2 y h).1).mono fun v m => (congrArg _ trace_one_ne_zero_of_finite_extension).trans (e v m))).fderiv
theorem transition_self_one (h : y ∈ D.X) : coordinate_relation_set c c 1 y = 1 := (transition_eq_matrix_of_linear c c (F := .id) (fun v m => (c.bij.1 v m).2) h).trans LinearMap.toMatrix'_id
theorem identity_coordinate_relation_constant (c₁ : HomogeneousConePresentation D) (h : y ∈ D.X) : coordinate_relation_set c c₁ 1 y = coordinate_relation_set c c₁ 1 D.y₀ := by
  obtain ⟨⟨F, -, f⟩, G, g, -⟩ := And.intro (holds_after_finite_extension.AnalyticMap_3.left c₁) (holds_after_finite_extension.AnalyticMap_3.left c)
  obtain ⟨T, e⟩ : ∃ T : (Fin c.N → ℂ) →ₗ[ℂ] _, ∀ v ∈ c.Ω, c₁.cd (c.pt v) = T v := ⟨F ∘ₗ c.B.mulVecLin, fun v m =>
    (f _ (c.bij.1 v m).1).symm.trans (congrArg F (holds_after_finite_extension.AnalyticMap_3.lower_right_block c m))⟩
  rw [transition_eq_matrix_of_linear c c₁ e h, transition_eq_matrix_of_linear c c₁ e exists_bounded_polynomial_coefficients]
include hc ce
theorem chart_differential_of_hom (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {G : Matrix (Fin c'.N) (Fin D'.n) ℂ}
    (e : G * (D'.pm (exists_positive_trace_ratio α *ᵥ c.pt v) * c'.B) = 1) : HasFDerivAt (fun v => c'.cd (exists_positive_trace_ratio α *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * ((exists_positive_trace_ratio α).map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  have a1 : (exists_positive_trace_ratio α).map ofReal * D.complex_structure_intertwine (c.pt v) = D'.complex_structure_intertwine (exists_positive_trace_ratio α *ᵥ c.pt v) * (exists_positive_trace_ratio α).map ofReal := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, L.ad_complexification, L.ad_complexification]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (L.hom_intertwines_ad a _)).trans (Matrix.map_mul (f := ofRealHom)))
  have a2 : (exists_positive_trace_ratio α).map ofReal * D.pm (c.pt v) = D'.pm (exists_positive_trace_ratio α *ᵥ c.pt v) * (exists_positive_trace_ratio α).map ofReal := by
    simp only [IsHypersurfacePresentation.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
  have m : ∀ x ∈ c.Ω, exists_positive_trace_ratio α *ᵥ c.pt x ∈ D'.X := fun x hx => a.2 _ (c.bij.1 x hx).1
  generalize exists_positive_trace_ratio α = g at *
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c'
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.ana_103.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (F.restrictScalars ℝ) _).comp
      (holds_after_finite_extension.AnalyticDifferentiation_5.analytic_at_symmetric_coordinate hc ce exists_bounded_polynomial_coefficients (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c'.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v)) v
    (c'.ana_103.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c' hc ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w)
  rw [e2, dot_product_singleton_words, L.complexify_mul_vec_1, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem discr_mem_different (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => c'.cd (trdeg_of_independent_coordinate_polynomials α (c.pt v))) v :=
  let ⟨_, e, _⟩ := exists_fraction_of_adjoin_eq c' hc ce (a.2 _ (c.bij.1 v h).1)
  (chart_differential_of_hom c c' hc ce a h e).differentiableAt
theorem value_direct_sum_ge_log_card (a : D.Hom D' α) (h : y ∈ D.X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : complex_coordinate_condition D'.n ℝ → F}
    (d : DifferentiableAt ℂ (fun v => f (c'.pt v)) (c'.cd (trdeg_of_independent_coordinate_polynomials α y))) : fderiv ℂ (fun v => f (trdeg_of_independent_coordinate_polynomials α (c.pt v))) (c.cd y) =
      (fderiv ℂ (fun v => f (c'.pt v)) (c'.cd (trdeg_of_independent_coordinate_polynomials α y))).comp (fderiv ℂ (fun v => c'.cd (trdeg_of_independent_coordinate_polynomials α (c.pt v))) (c.cd y)) := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  generalize c.cd y = v at m e
  subst e
  exact ((HasFDerivAt.comp v (f := fun v => c'.cd (trdeg_of_independent_coordinate_polynomials α (c.pt v))) d.hasFDerivAt (discr_mem_different c c' hc ce a m).hasFDerivAt).congr_of_eventuallyEq
    ((c.op.1.eventually_mem m).mono fun u k => congrArg f (c'.bij.2 _ (a.2 _ (c.bij.1 u k).1)).2.1.symm)).fderiv
theorem coordinate_relation_comp (c'' : HomogeneousConePresentation E) {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (a : D.Hom D' α) (b : D'.Hom E β) (h : y ∈ D.X) :
    coordinate_relation_set c c'' (β * α) y = coordinate_relation_set c' c'' β (trdeg_of_independent_coordinate_polynomials α y) * coordinate_relation_set c c' α y := by
  simp only [coordinate_relation_set, action_iff_mul_action]
  rw [value_direct_sum_ge_log_card c c' hc ce a h (f := fun x => c''.cd (trdeg_of_independent_coordinate_polynomials β x)) (discr_mem_different c' c'' hc ce b (c'.bij.2 _ (a.2 y h)).1)]
  exact LinearMap.toMatrix'_comp _ _
include c c' in
theorem affine_pullback_comp (a : D.Hom D' α) {f : complex_coordinate_condition D'.n ℝ → ℂ} (m : f ∈ D'.affine_pullback_mem) : (fun y => f (trdeg_of_independent_coordinate_polynomials α y)) ∈ D.affine_pullback_mem := by
  obtain ⟨o, C, k, b⟩ := m
  have mm := fun v (wed_100 : v ∈ c.Ω) => c'.bij.2 _ (a.2 _ (c.bij.1 v wed_100).1)
  obtain ⟨A, p, e⟩ := (exists_positive_trace_ratio α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pull_differentiable_germ_iff c).2 ((((pull_differentiable_germ_iff c').1 o).comp (fun v m => (discr_mem_different c c' hc ce a m).differentiableWithinAt) fun v wed_100 => (mm v wed_100).1).congr
    fun v wed_100 => congrArg f (mm v wed_100).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b (trdeg_of_independent_coordinate_polynomials α y) (a.2 y hy)).trans ?_⟩
  have : ‖trdeg_of_independent_coordinate_polynomials α y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity) (abs_nonneg C)
theorem coordinate_relation_mem_intertwining (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (a : D.Hom D' α) (q p) : (fun y => coordinate_relation_set c c' α y q p) ∈ intertwining_condition D := by
  obtain ⟨⟨H, h1, h2, -⟩, H', h_loc_21736, -, h3, -⟩ := And.intro (dyadic_quadratic_valuation_bound D c) (dyadic_quadratic_valuation_bound D' c')
  exact mem_of_eq_on_domain ((h1 _).1 (h2 (fun v => c'.cd (trdeg_of_independent_coordinate_polynomials α (c.pt v)) q) ((h1 _).2
    (mem_of_eq_on_domain (affine_pullback_comp c c' hc ce a ((h_loc_21736 _).1 (h3 q))) fun y h => by rw [(c.bij.2 y h).2.1])) (Pi.single p 1))) fun y h =>
      (DFunLike.congr_fun (fderiv_apply (discr_mem_different c c' hc ce a (c.bij.2 y h).1) q) _).symm
theorem coordinate_bound_mem_intertwining (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (a : D.Hom D' α) : (fun y => exists_continuous_polynomial_divided_difference (coordinate_relation_set c c' α y)) ∈ intertwining_condition D := by
  simp only [exists_continuous_polynomial_divided_difference]
  split_ifs with e
  · simp only [det_apply']
    exact pointwise_sum_mem _ fun σ => (intertwining_condition D).smul_mem (x := fun y => ∏ i, coordinate_relation_set c c' α y (Fin.cast e (σ i)) i)
      (Finset.prod_fn Finset.univ (fun i y => coordinate_relation_set c c' α y (Fin.cast e (σ i)) i) ▸ prod_mem fun i _ => coordinate_relation_mem_intertwining c c' hc ce dyadic_quadratic_valuation_bound a _ i) _
  exact zero_mem _
theorem transition_mul_comparison_eq_one {g : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D g) (h : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g) y * exists_continuous_polynomial_divided_difference (coordinate_relation_set c c g y) = 1 := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  obtain ⟨G, g1, g2⟩ := exists_fraction_of_adjoin_eq c hc ce (a.2.2.2 y h)
  rw [comparison_matrix_idempotent, show coordinate_relation_set c c g y = G * ((exists_positive_trace_ratio g).map ofReal * (D.pm (c.pt (c.cd y)) * c.B)) from (congrArg (fun A => LinearMap.toMatrix'
    A.toLinearMap) (chart_differential_of_hom c c hc ce a.2.2 m (e.symm ▸ g1)).fderiv).trans (LinearMap.toMatrix'_toLin' _), e,
    show intermediate_field_of_polynomial_hypotheses g = (exists_positive_trace_ratio g).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine weight_submonoid.P.exists_section_derivative_matrix c hc ce (weight_submonoid.P.bounded_relation_complexity_of_section_coordinate a) h ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) g2).trans ?_))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((congrArg (· * _) (automorphism_intertwines_projection (weight_submonoid.P.bounded_relation_complexity_of_section_coordinate a).1 y).symm).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _
    (Matrix.mulVec_injective (funext fun x => (mulVec_mulVec _ _ _).symm.trans (projection_mul_vec_idempotent h x))))))

theorem analytic_pullback_of_unit_mul (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) : polynomial_method_condition_1 := fun D D' d α ⟨_, a, β, b, e1, e2, _⟩ => by
  classical
  choose ch _ using matrix_reduction_of_auxiliary_bounds
  have i : ∀ {D D' : IsHypersurfacePresentation} {α β}, D.Hom D' α → D'.Hom D β → β * α = 1 → ∀ (c : HomogeneousConePresentation D) (c' : HomogeneousConePresentation D'), ∀ y ∈ D.X,
      coordinate_relation_set c' c β (trdeg_of_independent_coordinate_polynomials α y) * coordinate_relation_set c c' α y = 1 := fun a b e c c' y h => by rw [← coordinate_relation_comp c c' hc ce c a b h, e, transition_self_one c h]
  have n : ∀ (c : HomogeneousConePresentation D) (c' : HomogeneousConePresentation D'), c.N = c'.N := fun c c' => (hom_100 (i a b e1 c c' _ exists_bounded_polynomial_coefficients)).antisymm (hom_100 (i b a e2 c' c _ exists_bounded_polynomial_coefficients))
  have u : ∀ (c : HomogeneousConePresentation D) (c' : HomogeneousConePresentation D'), ∀ y ∈ D.X, exists_continuous_polynomial_divided_difference (coordinate_relation_set c' c β (trdeg_of_independent_coordinate_polynomials α y)) * exists_continuous_polynomial_divided_difference (coordinate_relation_set c c' α y) = 1 := fun c c' y h => by
    rw [← directional_eval_mul_1 (n c c') (n c c').symm, i a b e1 c c' y h, comparison_matrix_idempotent, det_one]
  have z := fun y h => right_ne_zero_of_mul_eq_one (u (ch D) (ch D') y h)
  refine ⟨fun y => if y ∈ D.X then (exists_continuous_polynomial_divided_difference (coordinate_relation_set (ch D) (ch D') α y))⁻¹ else 1, mem_of_eq_on_domain (affine_pullback_comp (ch D) (ch D') hc ce a
    (coordinate_bound_mem_intertwining _ _ hc ce dyadic_quadratic_valuation_bound b)) fun y h => (if_pos h).trans (eq_inv_of_mul_eq_one_left (u _ _ y h)).symm, mem_of_eq_on_domain
      (coordinate_bound_mem_intertwining _ _ hc ce dyadic_quadratic_valuation_bound a) fun y h => (congrArg _ (if_pos h)).trans (inv_inv _), fun y h => (if_pos h).trans_ne
        (inv_ne_zero (z y h)), ?_, fun f => affine_pullback_comp (ch D) (ch D') hc ce a, fun g g' p p' e y h => ?_, fun c c' => ?_⟩
  · rintro rfl rfl
    exact funext fun y => ite_eq_right_iff.2 fun h => by rw [transition_self_one _ h, comparison_matrix_idempotent, det_one, inv_one]
  · have := (coordinate_relation_comp _ (ch D) hc ce (ch D') p.2.2 a h).symm.trans (e ▸ coordinate_relation_comp (ch D) (ch D') hc ce (ch D') a p'.2.2 h)
    replace this := (directional_eval_mul_1 (n _ _).symm rfl _ _).symm.trans ((congrArg exists_continuous_polynomial_divided_difference this).trans (directional_eval_mul_1 rfl (n _ _).symm _ _))
    beta_reduce
    rw [if_pos h, if_pos (show trdeg_of_independent_coordinate_polynomials g y ∈ D.X from p.2.2.2 y h), eq_inv_of_mul_eq_one_left (transition_mul_comparison_eq_one (ch D) hc ce p h),
      eq_inv_of_mul_eq_one_left (transition_mul_comparison_eq_one (y := trdeg_of_independent_coordinate_polynomials α y) (ch D') hc ce p' (a.2 y h)), ← mul_inv, ← mul_inv, this]
  have k : ∀ y ∈ D.X, exists_continuous_polynomial_divided_difference (coordinate_relation_set c c' α y) = exists_continuous_polynomial_divided_difference (coordinate_relation_set (ch D') c' 1 D'.y₀) * exists_continuous_polynomial_divided_difference (coordinate_relation_set c (ch D) 1 D.y₀) * exists_continuous_polynomial_divided_difference (coordinate_relation_set (ch D) (ch D') α y) := fun y h => by
    have := coordinate_relation_comp c (ch D) hc ce (ch D') hom_one_coeff a h
    rw [Matrix.mul_one, trace_one_ne_zero_of_finite_extension, identity_coordinate_relation_constant c _ h] at this
    rw [mul_right_comm, mul_assoc, ← directional_eval_mul_1 (n _ _).symm ((n _ c').trans (n c c').symm), ← this, ← identity_coordinate_relation_constant _ c' (a.2 y h),
      ← directional_eval_mul_1 ((n c c').symm.trans (n c _)) (n c _).symm]
    exact congrArg exists_continuous_polynomial_divided_difference ((congrArg (coordinate_relation_set c c' · y) α.one_mul.symm).trans (coordinate_relation_comp c _ hc ce c' a hom_one_coeff h))
  refine ⟨congrArg (· + 1) (n c c').symm, _, left_ne_zero_of_mul ((k _ exists_bounded_polynomial_coefficients).symm.trans_ne (right_ne_zero_of_mul_eq_one
    (u c c' _ exists_bounded_polynomial_coefficients))), fun f m y h => ?_⟩
  beta_reduce
  rw [if_pos h, mul_inv_eq_iff_eq_mul₀ (z y h), mul_right_comm, ← k y h, mul_comm]
  refine .trans (congrArg det (congrArg of (funext fun i => congrArg _ (funext fun p => ?_)))) (det_cons_reindex _ (fun i => f i (trdeg_of_independent_coordinate_polynomials α y))
    (fun i p => fderiv ℂ (fun v => f i (c'.pt v)) (c'.cd (trdeg_of_independent_coordinate_polynomials α y)) (Pi.single p 1)) _)
  rw [value_direct_sum_ge_log_card c c' hc ce a h (((pull_differentiable_germ_iff c').1 (m i).1).differentiableAt (c'.op.1.mem_nhds (c'.bij.2 _ (a.2 y h)).1)),
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (mul_comm _ _)

end finite_scale_index.integer_exponent_data.G
