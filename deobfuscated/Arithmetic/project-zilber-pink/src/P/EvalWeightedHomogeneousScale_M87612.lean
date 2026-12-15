import P.FieldRangeLeOfRatiosGenerate_M35278

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
open Matrix Complex Filter Topology AnalyticDerivatives_3
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.N.AnalyticDerivatives (matrix_condition_mul_1 product_automorphism_inv)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients exists_chart_for_parameter_fiber E orbit_approximation annihilator_estimate_of_mem projection_projection_eq_inter)
variable {D : IsHypersurfacePresentation} {y y' : complex_coordinate_condition D.n ℝ} {f f' f'' g g' : differential_generation_condition D} {k l : ℕ} (K : ScaledLaurentMonomialData D) (c : RationalAndLocalMatrixData D)

theorem exists_idempotent_of_prime_components {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (h : A * A = A) :
    ∃ m : ℕ, A.trace = m ∧ (m = 0 → A = 0) := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' A)) (toLin' A) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨x, rfl⟩
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (trace_toLin'_eq A).symm.trans p.trace, fun z =>
    toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z))⟩
theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (v : κ → ℂ) :
    t ^ j * MvPolynomial.eval v P = MvPolynomial.eval (fun i => t * v i) P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = j := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem exists_map_of_cone_preserving {a b d : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b d ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem map_one_automorphism {a : Type} [DecidableEq a] (σ : ℂ ≃+* ℂ) : (1 : Matrix a a ℂ).map σ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem matrix_map_symm_map_1 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A :=
  Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem ring_equiv_comp_mul_vec (σ : ℂ ≃+* ℂ) (G : transform_compatible D.n ℂ) (v : complex_coordinate_condition D.n ℂ) : σ ∘ (G *ᵥ v) = G.map σ *ᵥ (σ ∘ v) :=
  (map_mul_vec_comp_eq_comp_mul_vec (σ : ℂ →+* ℂ) G v).symm

def sec_103 (w : List (ℂ × complex_coordinate_condition D.n ℂ)) (k : ℕ) (f : differential_generation_condition D) (y : complex_coordinate_condition D.n ℝ) : ℂ := tendsto_diagonal_of_uniform K.V w (K.hat k f) (1, K.cd y)
theorem iterated_deriv_smul_eventually {F : ℂ × (Fin K.N → ℂ) → ℂ} {p} (h : AnalyticAt ℂ F p) (a : ℂ) (w) : tendsto_diagonal_of_uniform K.V w (a • F) =ᶠ[𝓝 p] a • tendsto_diagonal_of_uniform K.V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (germ_congr_of_eventually_eq ih).trans ((analytic_at_iterated_directional_derivative (analytic_at_potential K) h w).eventually_analyticAt.mono fun q b =>
      DFunLike.congr_fun (fderiv_const_smul b.differentiableAt a) _)
theorem hat_smul (a : ℂ) : K.hat k (a • f) = a • K.hat k f := funext fun _ => mul_left_comm _ _ _
theorem automorphy_factor_smul (hy : y ∈ D.X) (h : analytic_at_point D f y) (a : ℂ) (w) : sec_103 K w k (a • f) y = a * sec_103 K w k f y := by
  rw [sec_103, hat_smul]; exact (iterated_deriv_smul_eventually K (analytic_at_hat K hy h 1) a w).eq_of_nhds
theorem differentiable_point_germ_smul (h : analytic_at_point D f y) (a : ℂ) : analytic_at_point D (a • f) y :=
  let ⟨_, p, q⟩ := h
  ⟨_, (analyticAt_const (v := a)).mul p, q.mono fun _ e => congrArg (a * ·) e⟩
theorem eval_weighted_homogeneous_scale (hy : y ∈ D.X) (h : analytic_at_point D f y) (s : ℂ) (w) : tendsto_diagonal_of_uniform K.V w (K.hat k f) (s, K.cd y) = s ^ k * sec_103 K w k f y := by
  let Φ := (s • ContinuousLinearMap.fst ℂ ℂ (Fin K.N → ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ (Fin K.N → ℂ))
  have := (pull (τ := id) (p := (1, K.cd y)) (p' := (s, K.cd y)) (analytic_at_potential K) (Φ.analyticAt _) (Prod.ext (mul_one s) rfl) (fun x => .of_forall fun q =>
    (DFunLike.congr_fun Φ.fderiv _).trans (Prod.ext (mul_assoc _ _ _).symm rfl)) (analytic_at_hat K (k := k) hy h s)).2.2 w
  rw [List.map_id, show K.hat k f ∘ Φ = K.hat k (s ^ k • f) from funext fun q =>
    (congrArg (· * _) ((mul_pow s q.1 k).trans (mul_comm _ _))).trans (mul_assoc _ _ _)] at this
  exact this.symm.trans (automorphy_factor_smul K hy h _ w)
theorem conjugate_section_factor : K.J c k f f' ↔ analytic_at_point D f c.y ∧ analytic_at_point D f' c.y' ∧
    ∀ w, c.σ (sec_103 K w k f c.y) = c.s ^ k * sec_103 K (w.map c.τ) k f' c.y' :=
  ⟨fun h => have b := analytic_of_hat_analytic K c.ok.2.1 c.ok.2.2.2.1 h.2.1
    ⟨analytic_of_hat_analytic K c.ok.1 one_ne_zero h.1, b, fun w => (h.2.2 w).trans (eval_weighted_homogeneous_scale K c.ok.2.1 b _ _)⟩,
  fun ⟨a, b, h⟩ => ⟨analytic_at_hat K c.ok.1 a _, analytic_at_hat K c.ok.2.1 b _, fun w => (h w).trans (eval_weighted_homogeneous_scale K c.ok.2.1 b _ _).symm⟩⟩
theorem hat_eventually_eq (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) (s : ℂ) : K.hat k f =ᶠ[𝓝 (s, K.cd y)] K.hat k g :=
  (((tendsto_chart_inverse K hy).comp (continuousAt_snd (p := (s, K.cd y))).tendsto).eventually e).mono fun q a => congrArg (q.1 ^ k * ·) a
theorem ring : ∃ S : Subring _, (∀ F F', (F, F') ∈ S ↔ K.G c F F') ∧ ∀ a, ((fun _ => a), fun _ => c.σ a) ∈ S :=
  ⟨_, fun F F' => ⟨const (analytic_at_potential K) 0 (F, F'), fun h => Subring.subset_closure (Or.inr h)⟩, fun a =>
    Subring.subset_closure (Or.inr (const (analytic_at_potential K) a _ (Subring.subset_closure (Or.inl rfl))))⟩
theorem local_relation_iff_germ_eq (s : Function.Surjective c.τ) (h : K.J c k f f') : K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'' := by
  refine ⟨fun h' => ?_, fun e => conjugate_function_germs.congr h .rfl (hat_eventually_eq K c.ok.2.1 e _)⟩
  obtain ⟨S, m, -⟩ := ring K c
  have z := conjugate_function_germs.exists_bounded_local_ideal_expansion (analytic_at_potential K) ((m _ _).1 (sub_mem ((m _ _).2 h) ((m _ _).2 h'))) (fun q => (s (q.1 / c.s, K.B *ᵥ q.2)).imp
    fun x e => (congrArg (K.V · _) e).trans ((pairing_apply_matrix_vector K _ _ _).trans (Prod.ext (mul_div_cancel₀ _ c.ok.2.2.2.1) rfl)))
    (.of_eq (sub_self _))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (K.ana_103.2 _ c.ok.2.1)).eventually z, self_mem_nhdsWithin] with x e hx
  have e : c.s ^ k * f' (K.pt (K.cd x)) - c.s ^ k * f'' (K.pt (K.cd x)) = 0 := e
  rw [(K.bij.2 x hx).2.1] at e
  exact mul_left_cancel₀ (pow_ne_zero k c.ok.2.2.2.1) (sub_eq_zero.1 e)
theorem galois_compatibility_homogeneous_eval {κ : Type} {j : ℕ} {θ θ' : complex_coordinate_condition D.n ℝ → κ → ℂ} {P : MvPolynomial κ ℂ} (h : K.theta_pair_condition c k θ θ') (p : P.IsHomogeneous j) :
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ)) := by
  obtain ⟨S, m, o⟩ := ring K c
  have e : ∀ (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (K.hat (k * j) fun y => MvPolynomial.eval (θ y) P) =
      fun q => MvPolynomial.eval (fun i => K.hat k (θ · i) q) P := fun θ P p => funext fun q =>
    (congrArg (· * _) (pow_mul _ _ _)).trans (hom p _ _)
  rw [ScaledLaurentMonomialData.J, e θ P p, e θ' _ (p.map _), ← m]
  clear p
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C]; exact o a
  | add P Q a b => simp only [map_add]; exact add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]; exact mul_mem a ((m _ _).2 (h i))

variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (ch : analytic_matrix_condition_17)
include weighted_projectors_mul_inverse ch
omit K in
theorem subset_polynomial_exp_ad : orbit_approximation ((D.exi_101 c.y).map c.σ) (D.exi_101 c.y') c.h := by
  obtain ⟨hy, hy', a, -, e⟩ := c.ok
  have p : (D.exi_101 c.y).map c.σ * (D.exi_101 c.y).map c.σ = (D.exi_101 c.y).map c.σ := by rw [← exists_map_of_cone_preserving, projection_projection_eq_inter hy]
  have q := projection_projection_eq_inter hy'
  rw [mul_assoc] at e
  have t : ∀ y ∈ D.X, (D.exi_101 y).trace = (D.exi_101 D.y₀).trace := fun y h => by
    have := theta_integer_translation (M := 1) (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse h) (by rw [one_mul, projection_projection_eq_inter exists_bounded_polynomial_coefficients])
    rwa [mul_one, mul_nonsing_inv _ (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse h).u, mul_one, mul_one] at this
  have t' : ((D.exi_101 c.y).map c.σ).trace = (D.exi_101 c.y').trace := by
    obtain ⟨m, hm, -⟩ := exists_idempotent_of_prime_components (projection_projection_eq_inter hy)
    rw [t _ hy', ← t _ hy, hm, ← map_natCast c.σ, ← hm]
    exact (map_sum c.σ _ _).symm
  generalize (D.exi_101 c.y).map c.σ = P at *
  generalize D.exi_101 c.y' = Q at *
  obtain ⟨m, h1, h2⟩ := exists_idempotent_of_prime_components (A := Q - c.h * (P * (c.h⁻¹ * Q))) (by
    have e' : ∀ X, Q * (c.h * (P * X)) = c.h * (P * X) := fun X => by rw [← mul_assoc c.h, ← mul_assoc, e]
    simp only [mul_sub, sub_mul, mul_assoc, q, e', nonsing_inv_mul_cancel_left _ _ a.1, analytic_on_complex_ball.P.mul_assoc_of_mul_eq p, sub_self, sub_zero])
  rw [trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, e, trace_mul_comm,
    nonsing_inv_mul_cancel_left _ _ a.1, t', sub_self] at h1
  exact ⟨a.1, p, q, e, (nonsing_inv_mul_cancel_left _ _ a.1).symm.trans
    (congrArg (c.h⁻¹ * ·) (sub_eq_zero.1 (h2 (Nat.cast_eq_zero.1 h1.symm))).symm)⟩
omit c in
theorem projection_inverse_identities (hy : y ∈ D.X) : D.exi_101 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.exi_101 y) = D.exi_101 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := star_matrix_inverse_identities K
  have b : D.exi_101 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.exi_101 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, analytic_on_complex_ball.P.exists_coordinate_slice_degree_lt_three ch weighted_projectors_mul_inverse hy,
      mul_nonsing_inv_cancel_left _ _ (annihilator_estimate_of_mem ch weighted_projectors_mul_inverse hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.exi_101 _), (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy).2.2, b, q]
theorem valuation_comparison_of_linear_forms : c.h * (E D c.y * K.B.map star).map c.σ =
    E D c.y' * K.B.map star * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ) := by
  rw [← (projection_inverse_identities K weighted_projectors_mul_inverse ch c.ok.1).1, exists_map_of_cone_preserving _ (D.exi_101 _), Matrix.mul_assoc _ c.h, ← Matrix.mul_assoc c.h, ← (subset_polynomial_exp_ad c weighted_projectors_mul_inverse ch).a,
    Matrix.mul_assoc (D.exi_101 _), ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (_ * K.B.map star),
    (projection_inverse_identities K weighted_projectors_mul_inverse ch c.ok.2.1).2.1]
theorem exists_inverse_symmetry : ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧
    c.σ (K.lam d) * K.lam c = 1 ∧ (∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧ (∀ x, d.τ (c.τ x) = x) ∧ ∀ x, c.τ (d.τ x) = x := by
  obtain ⟨hy, hy', a, s, -⟩ := c.ok
  let d : RationalAndLocalMatrixData D := ⟨c.σ.symm, c.y', c.y, c.h⁻¹.map c.σ.symm, c.σ.symm c.s⁻¹, hy', hy,
    product_field_automorphism_map (c.σ.symm : ℂ →+* ℂ) (product_automorphism_inv a (mul_nonsing_inv _ a.1)), (map_ne_zero _).2 (inv_ne_zero s), by
      have := congrArg (·.map c.σ.symm) (subset_polynomial_exp_ad c weighted_projectors_mul_inverse ch).b
      simp only [exists_map_of_cone_preserving] at this
      rwa [show ((D.exi_101 c.y).map c.σ).map c.σ.symm = D.exi_101 c.y from matrix_map_symm_map_1 c.σ.symm _, ← mul_assoc] at this⟩
  have t1 : ∀ x, d.τ (c.τ x) = x := fun x => Prod.ext (c.σ.symm_apply_apply _) ((ring_equiv_comp_mul_vec _ _ _).symm.trans (by
    show _ ∘ (c.h⁻¹ *ᵥ c.h *ᵥ _) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
    exact funext fun i => c.σ.symm_apply_apply _))
  have t2 : ∀ x, c.τ (d.τ x) = x := fun x => Prod.ext (c.σ.apply_symm_apply _) (by
    show c.h *ᵥ (c.σ ∘ (c.h⁻¹.map c.σ.symm *ᵥ _)) = _
    rw [ring_equiv_comp_mul_vec, matrix_map_symm_map_1, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]
    exact funext fun i => c.σ.apply_symm_apply _)
  refine ⟨d, rfl, rfl, rfl, rfl, ?_, fun k f f' => ?_, t1, t2⟩
  · show c.σ (c.σ.symm c.s⁻¹ * (K.A.map star * c.h⁻¹.map c.σ.symm * (E D c.y' * K.B.map star).map c.σ.symm).det) *
      (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) = 1
    rw [map_mul, c.σ.apply_symm_apply, mul_mul_mul_comm, inv_mul_cancel₀ s, one_mul, c.σ.map_det, ← det_mul,
      RingEquiv.mapMatrix_apply, exists_map_of_cone_preserving, exists_map_of_cone_preserving, matrix_map_symm_map_1, matrix_map_symm_map_1, Matrix.mul_assoc, ← valuation_comparison_of_linear_forms K c weighted_projectors_mul_inverse ch, Matrix.mul_assoc,
      ← Matrix.mul_assoc c.h⁻¹, nonsing_inv_mul _ a.1, Matrix.one_mul, ← exists_map_of_cone_preserving, (projection_inverse_identities K weighted_projectors_mul_inverse ch hy).2.2, map_one_automorphism, det_one]
  rw [conjugate_section_factor, conjugate_section_factor]
  refine ⟨fun ⟨p, q, h⟩ => ⟨q, p, fun w => c.σ.injective ?_⟩, fun ⟨q, p, h⟩ => ⟨p, q, fun w => ?_⟩⟩
  · show c.σ (c.σ.symm _) = c.σ (c.σ.symm c.s⁻¹ ^ k * sec_103 K _ k f c.y)
    rw [map_mul, map_pow, h, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := c.τ ∘ d.τ) t2, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ s, one_pow, one_mul]
  · have : c.σ (c.σ.symm (sec_103 K _ k f' c.y')) = c.σ (c.σ.symm c.s⁻¹ ^ k * sec_103 K _ k f c.y) := congrArg c.σ (h (w.map c.τ))
    rw [map_mul, map_pow, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := d.τ ∘ c.τ) t1] at this
    rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ s, one_pow, one_mul]
theorem exists_composite_multiplier (d : RationalAndLocalMatrixData D) (e : d.y = c.y') : ∃ e : RationalAndLocalMatrixData D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧
    e.h = d.h * c.h.map d.σ ∧ e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'' := by
  refine ⟨⟨c.σ.trans d.σ, c.y, d.y', d.h * c.h.map d.σ, d.σ c.s * d.s, c.ok.1, d.ok.2.1,
    matrix_condition_mul_1 d.ok.2.2.1 (product_field_automorphism_map (d.σ : ℂ →+* ℂ) c.ok.2.2.1), mul_ne_zero ((map_ne_zero _).2 c.ok.2.2.2.1) d.ok.2.2.2.1, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ?_, fun k f f' f'' => ?_⟩
  · show _ * ((D.exi_101 c.y).map c.σ).map d.σ = _ * ((D.exi_101 c.y).map c.σ).map d.σ
    rw [mul_assoc, mul_assoc, ← exists_map_of_cone_preserving, ← (subset_polynomial_exp_ad c weighted_projectors_mul_inverse ch).a, exists_map_of_cone_preserving _ (D.exi_101 _), ← e, ← mul_assoc d.h, ← mul_assoc, (subset_polynomial_exp_ad d weighted_projectors_mul_inverse ch).a]
  · show d.σ c.s * d.s * (K.A.map star * (d.h * c.h.map d.σ) * ((E D c.y * K.B.map star).map c.σ).map d.σ).det =
      d.σ (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) *
        (d.s * (K.A.map star * d.h * (E D d.y * K.B.map star).map d.σ).det)
    rw [map_mul, mul_mul_mul_comm, d.σ.map_det, mul_comm (det _), ← det_mul, RingEquiv.mapMatrix_apply,
      Matrix.mul_assoc (_ * d.h), ← exists_map_of_cone_preserving, e, ← valuation_comparison_of_linear_forms K c weighted_projectors_mul_inverse ch, exists_map_of_cone_preserving _ c.h]
    simp only [Matrix.mul_assoc]
  · rw [conjugate_section_factor, conjugate_section_factor, conjugate_section_factor]
    refine fun ⟨p, _, h⟩ ⟨_, q, h'⟩ => ⟨p, q, fun w => ?_⟩
    rw [e] at h'
    show d.σ (c.σ (sec_103 K w k f c.y)) = (d.σ c.s * d.s) ^ k * sec_103 K _ k f'' d.y'
    rw [h, map_mul, map_pow, h', List.map_map, mul_pow, mul_assoc]
    congr 4
    exact funext fun x => Prod.ext rfl ((congrArg (d.h *ᵥ ·) (ring_equiv_comp_mul_vec _ _ _)).trans (mulVec_mulVec _ _ _))
theorem homogeneous_block_relation (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (e : c.σ = .refl ℂ) : real_pair_transform_condition D c.h c.y c.y' ∧
    ∀ k f', analytic_at_point D f' c.y' → K.J c k (K.lam c ^ k • exists_homogeneous_block_restriction D c.h k f') f' := by
  have m := subset_polynomial_exp_ad c weighted_projectors_mul_inverse ch
  obtain ⟨σ, y, y', G, s, hy, hy', a, s0, o⟩ := c
  obtain rfl : σ = .refl ℂ := e
  obtain ⟨d1, d2⟩ : D.pm y * G⁻¹ * D.pm y' = D.pm y * G⁻¹ ∧ D.pm y' * G * D.pm y = D.pm y' * G := projection_mul_transport_absorb (RingHom.id ℂ) a m
  have q : N.AnalyticDerivatives.map_mod_principal (ad D.L ℂ (G *ᵥ block_mem_lie_algebra_iff y)) = G * D.pm y * G⁻¹ :=
    (mul_nonsing_inv_cancel_right G _ a.1).symm.trans (congrArg (· * G⁻¹) (N.AnalyticDerivatives.map_mod_intertwine (a.2 _).symm))
  have t : real_pair_transform_condition D G y y' := ⟨hy', N.AnalyticDerivatives.projection_fixes_eigenvector (N.AnalyticDerivatives.adjoint_sub_eq_smul_imaginary_unit (N.AnalyticDerivatives.mem_of_coordinate_extension hy') (by
    rw [q, mul_assoc G, mul_assoc G]
    exact congrArg _ d1) (by
      rw [q, ← mul_assoc, ← mul_assoc]
      exact (congrArg (· * G⁻¹) d2).trans (mul_nonsing_inv_cancel_right G _ a.1)))⟩
  refine ⟨t, fun k f' h => ?_⟩
  have C := complex_of_rooted_direction_system weighted_projectors_mul_inverse ch permuted_coordinate_valuation_gap D K G a
  rw [conjugate_section_factor]
  refine ⟨differentiable_point_germ_smul ((C y hy y' t).2.2.2 k f' h).1 _, h, fun w => (automorphy_factor_smul K hy ((C y hy y' t).2.2.2 k f' h).1 _ w).trans ?_⟩
  have n := automorphy_factor_ne_zero_3 ch weighted_projectors_mul_inverse hy a t
  have := (analytic_germ_compatibility_closure (V := K.V) (σ := .refl ℂ) (τ := fun x => (x.1, G *ᵥ x.2)) (p := (1, K.cd y)) (p' := ((D.automorphy_factor_pow_ne_zero_and_continuous G y)⁻¹, K.cd y'))
    {b | ∃ u, analytic_at_point D u y' ∧ b = (K.hat k (exists_homogeneous_block_restriction D G k u), K.hat k u)} (by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := ((C y hy y' t).2.2.2 k u hu).1
      have h2 := hat_derivative_eventually_eq K (k := k) hy' hu (D.automorphy_factor_pow_ne_zero_and_continuous G y)⁻¹
      refine ⟨analytic_at_hat K hy h1 _, analytic_at_hat K hy' hu _, ?_, fun x => ⟨_, Subring.subset_closure ⟨_, analytic_of_hat_analytic K hy' (inv_ne_zero n)
        ((analytic_at_directional_operator (analytic_at_potential K) (analytic_at_hat K hy' hu _)).congr (h2 (x.1, G *ᵥ x.2))), rfl⟩,
          (hat_derivative_eventually_eq K hy h1 _ x).trans (hat_eventually_eq K hy ?_ _), h2 _⟩⟩
      · show 1 ^ k * exists_homogeneous_block_restriction D G k u (K.pt (K.cd y)) = _ ^ k * u (K.pt (K.cd y'))
        rw [(K.bij.2 y hy).2.1, (K.bij.2 y' hy').2.1, exists_homogeneous_block_restriction, (C y hy y' t).1, one_pow, one_mul, inv_pow, div_eq_inv_mul]
      · obtain ⟨φ, hu⟩ := hu
        filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((C y hy y' t).2.1 _ (SubmoduleLimitModel.mab_100 ch hu hy')),
          self_mem_nhdsWithin] with z r hz
        rw [Pi.add_apply, ((C z hz _ (r a).1).2.2.2 k u ⟨φ, (r a).2.2⟩).2]
        simp only [exists_homogeneous_block_restriction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc])
    _ (Subring.subset_closure ⟨f', h, rfl⟩)).2.2 w
  refine (congrArg₂ (· ^ k * ·) (congrArg (s * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (det_mul_coordinate_product_eq_one K G y).symm))
    (this.trans (eval_weighted_homogeneous_scale K hy' h _ _))).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ n]
  rfl

omit K c in
theorem analytic_continuity_of_polynomial_complexity (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) : analytic_continuity_condition_9 := fun D K c => by
  obtain ⟨d, d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero, t1, t2⟩ := exists_inverse_symmetry K c weighted_projectors_mul_inverse ch
  have sc : Function.Surjective c.τ := fun x => ⟨_, t2 x⟩
  refine ⟨right_ne_zero_of_mul_eq_one valuation_bound_of_zero_free_polydisc, ⟨Function.LeftInverse.injective t1, sc⟩,
    exists_quartic_duplication_matrix (c.σ : ℂ →+* ℂ) c.ok.1 c.ok.2.2.1 (subset_polynomial_exp_ad c weighted_projectors_mul_inverse ch), fun k f f' h => ?_, fun _ _ _ _ _ _ => galois_compatibility_homogeneous_eval K c, fun t n => ?_,
    ⟨d, d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩, exists_composite_multiplier K c weighted_projectors_mul_inverse ch, fun e => ?_, fun G a y hy y' t => ?_⟩
  · obtain ⟨S, m, o⟩ := ring K c
    refine ⟨((conjugate_section_factor K c).1 h).1, ((conjugate_section_factor K c).1 h).2.1, ?_, fun _ => local_relation_iff_germ_eq K c sc h, fun l g g' a h' => ⟨?_, ?_⟩⟩
    · have : c.σ (1 ^ k * f (K.pt (K.cd c.y))) = c.s ^ k * f' (K.pt (K.cd c.y')) := h.2.2 []
      rwa [(K.bij.2 _ c.ok.1).2.1, (K.bij.2 _ c.ok.2.1).2.1, one_pow, one_mul] at this
    · have e : ∀ f g : differential_generation_condition D, K.hat (k + l) (f * g) = K.hat k f * K.hat l g := fun f g => funext fun q =>
        (congrArg (· * _) (pow_add _ _ _)).trans (mul_mul_mul_comm _ _ _ _)
      rw [ScaledLaurentMonomialData.J, e, e]
      exact (m _ _).1 (mul_mem ((m _ _).2 h) ((m _ _).2 h'))
    · rintro rfl
      have e : ∀ (a : ℂ) (f g : differential_generation_condition D), K.hat k (a • f + g) = (fun _ => a) * K.hat k f + K.hat k g := fun a f g =>
        funext fun q => (mul_add _ _ _).trans (congrArg (· + _) (mul_left_comm _ _ _))
      rw [ScaledLaurentMonomialData.J, e, e]
      exact (m _ _).1 (add_mem (mul_mem (o a) ((m _ _).2 h)) ((m _ _).2 h'))
  · refine ⟨⟨c.σ, c.y, c.y', c.h, c.s * t, c.ok.1, c.ok.2.1, c.ok.2.2.1, mul_ne_zero c.ok.2.2.2.1 n, c.ok.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, rfl, fun k f f' => ?_⟩
    have e : ∀ (h : analytic_at_point D f' c.y') w, (c.s * t) ^ k * sec_103 K w k f' c.y' = c.s ^ k * sec_103 K w k (t ^ k • f') c.y' :=
      fun h w => by rw [automorphy_factor_smul K c.ok.2.1 h, mul_pow, mul_assoc]
    rw [conjugate_section_factor, conjugate_section_factor]
    refine ⟨fun ⟨p, q, h⟩ => ⟨p, differentiable_point_germ_smul q _, fun w => (h w).trans (e q _)⟩, fun ⟨p, q, h⟩ => ?_⟩
    have q' := differentiable_point_germ_smul q (t ^ k)⁻¹
    rw [inv_smul_smul₀ (pow_ne_zero k n)] at q'
    exact ⟨p, q', fun w => (h w).trans (e q' _).symm⟩
  · obtain ⟨t, h⟩ := homogeneous_block_relation K c weighted_projectors_mul_inverse ch permuted_coordinate_valuation_gap e
    refine ⟨t, fun k f f' => ⟨fun j => ?_, fun ⟨p, q⟩ => conjugate_function_germs.congr (h k f' p) (hat_eventually_eq K c.ok.1 q.symm _) .rfl⟩⟩
    have p := ((conjugate_section_factor K c).1 j).2.1
    exact ⟨p, d3 ▸ (local_relation_iff_germ_eq K d (fun x => ⟨_, t1 x⟩) ((derivation_six_eq_zero _ _ _).1 j)).1 ((derivation_six_eq_zero _ _ _).1 (h k f' p))⟩
  · have n := automorphy_factor_ne_zero_3 ch weighted_projectors_mul_inverse hy a t
    exact ⟨⟨.refl ℂ, y, y', G, (D.automorphy_factor_pow_ne_zero_and_continuous G y)⁻¹, hy, t.1, a, inv_ne_zero n, (mul_assoc _ _ _).trans (analytic_on_complex_ball.P.aeval_preserves_congruence hy a t).a⟩,
      rfl, rfl, rfl, rfl, (congrArg (_ * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (det_mul_coordinate_product_eq_one K G y).symm)).trans
        (inv_mul_cancel₀ n)⟩

end finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
