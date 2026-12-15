import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.SumSqNormInnerMatrixMulVecEq_M87541
import P.AdditionFormulaDerivatives_M27141
import P.MatrixBoundsOfEntrywiseApprox_M96109
import P.SmoothContinuityCondition_M80590
import P.TrdegOfIndependentCoordinatePolynomial_M49080

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticDifferentiation_6
open finite_scale_index Matrix Complex Metric Filter Topology Function.Periodic
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 matrix_condition_quadratic_update map_mod_principal quadratic_projection_adjoint mul_right_cancel_of_regular)
open finite_scale_index.analytic_on_complex_ball.P (orbit_approximation exists_computable_bound E exists_bounded_polynomial_coefficients projection_projection_eq_inter mul_assoc_of_mul_eq)
open scoped Real
structure IrreducibleChartCriterion : Prop where
  (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (ev : N.continuous_independence_condition_1) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36)
variable {D : IsHypersurfacePresentation} {x y y' e : complex_coordinate_condition D.n ℝ} {A g : transform_compatible D.n ℂ}

def GermExpressionBound (A : transform_compatible D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ D.exi_101 y * A = A ∧ ∃ u, A * u = D.exi_101 y
theorem GermExpressionBound.trdeg_of_independent_coordinate_polynomials (h : GermExpressionBound A x) (a : ProductFieldAutomorphism D g) (t : real_pair_transform_condition D g x y) : GermExpressionBound (g * A) y := by
  obtain ⟨hx, h, u, k⟩ := h
  have m := analytic_on_complex_ball.P.aeval_preserves_congruence hx a t
  refine ⟨t.1, by rw [← h, ← mul_assoc g, mul_assoc_of_mul_eq m.a], u * (g⁻¹ * D.exi_101 y), ?_⟩
  rw [mul_assoc, mul_assoc_of_mul_eq k, m.b, mul_nonsing_inv_cancel_left _ _ m.u]
theorem GermExpressionBound.to (h : GermExpressionBound A x) (a : ProductFieldAutomorphism D g) (h' : GermExpressionBound (g * A) y) : real_pair_transform_condition D g x y := by
  obtain ⟨-, h, u, k⟩ := h
  obtain ⟨hy, h', u', k'⟩ := h'
  have s := (a.2 (block_mem_lie_algebra_iff x)).symm
  have q : matrix_condition_quadratic_update (ad D.L ℂ (g *ᵥ block_mem_lie_algebra_iff x)) * g = g * D.exi_101 x := by
    simp only [matrix_condition_quadratic_update, IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.complex_structure_intertwine, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, s, mul_assoc_of_mul_eq s]
  have t : ∀ {a b}, matrix_condition_quadratic_update (ad D.L ℂ b) * matrix_condition_quadratic_update (ad D.L ℂ a) = matrix_condition_quadratic_update (ad D.L ℂ a) → map_mod_principal (ad D.L ℂ a) * map_mod_principal (ad D.L ℂ b) = map_mod_principal (ad D.L ℂ a) :=
    fun h => transpose_injective (mul_right_cancel_of_regular (L.killing_det_ne_zero D.mem) (by rw [transpose_mul, mul_assoc, quadratic_projection_adjoint, ← mul_assoc, quadratic_projection_adjoint, mul_assoc, h]))
  refine ⟨hy, N.AnalyticDerivatives.projection_fixes_eigenvector (N.AnalyticDerivatives.adjoint_sub_eq_smul_imaginary_unit (N.AnalyticDerivatives.mem_of_coordinate_extension hy) (t (mul_right_cancel_of_regular a.1.ne_zero ?_)) (t ?_))⟩
  · rw [mul_assoc, q, ← k, ← mul_assoc g]; exact mul_assoc_of_mul_eq h' u
  · show _ * D.exi_101 y = D.exi_101 y
    rw [← k', mul_assoc g, mul_assoc_of_mul_eq q, mul_assoc, mul_assoc_of_mul_eq h]
theorem GermExpressionBound.mul (h : GermExpressionBound A y) (d : g.det ≠ 0) : GermExpressionBound (A * g) y :=
  ⟨h.1, mul_assoc_of_mul_eq h.2.1 g, h.2.2.elim fun u k => ⟨g⁻¹ * u, by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, k]⟩⟩
theorem GermExpressionBound.smul (h : GermExpressionBound A y) {t : ℂ} (n : t ≠ 0) : GermExpressionBound (t • A) y :=
  ⟨h.1, by rw [mul_smul_comm, h.2.1], h.2.2.elim fun u k => ⟨t⁻¹ • u, by rw [smul_mul_smul_comm, mul_inv_cancel₀ n, one_smul, k]⟩⟩
theorem real_pair_of_tendsto {l : Filter ℂ} [l.NeBot] {a b : ℂ → complex_coordinate_condition D.n ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (m : y ∈ D.X)
    (h : ∀ᶠ s in l, real_pair_transform_condition D g (a s) (b s)) : real_pair_transform_condition D g x y := by
  have c : Continuous (block_mem_lie_algebra_iff : complex_coordinate_condition D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous D.exi_101 := by unfold IsHypersurfacePresentation.exi_101 IsHypersurfacePresentation.complex_structure_intertwine ad block_mem_lie_algebra_iff; fun_prop
  have curve_point_vanishing_of_fiber_hypotheses : Continuous fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => block_mem_lie_algebra_iff p.2 - g *ᵥ block_mem_lie_algebra_iff p.1 :=
    (c.comp continuous_snd).sub ((continuous_const (y := g)).matrix_mulVec (c.comp continuous_fst))
  have integer_ring_criterion_of_saturation : Continuous fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => D.exi_101 p.2 := c2.comp continuous_snd
  have := (isClosed_eq (integer_ring_criterion_of_saturation.matrix_mulVec curve_point_vanishing_of_fiber_hypotheses) curve_point_vanishing_of_fiber_hypotheses).mem_of_tendsto (ha.prodMk_nhds hb) (h.mono fun _ u => u.2)
  exact ⟨m, this⟩

def assemble_coefficient_data (A : transform_compatible D.n ℂ) (o : Option (Fin D.n × Fin D.n)) : ℂ :=
  o.elim (exists_computable_bound (D.exi_101 D.y₀) A).det fun q => (A * (exists_computable_bound (D.exi_101 D.y₀) A).adjugate) q.1 q.2
theorem assembled_coeff_mem_subalgebra {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → transform_compatible D.n ℂ} (h : theta_conjugation_relation 𝓡 A) (o) : (fun s => assemble_coefficient_data (A s) o) ∈ 𝓡 := by
  have k : theta_conjugation_relation 𝓡 fun s => exists_computable_bound (D.exi_101 D.y₀) (A s) := (((theta_conjugation_relation.const _).mul h).mul (theta_conjugation_relation.const _)).add (theta_conjugation_relation.const _)
  let B : transform_compatible D.n 𝓡 := of fun i j => ⟨_, k i j⟩
  let φ := fun s => (Pi.evalRingHom (fun _ => ℂ) s).comp 𝓡.val.toRingHom
  rcases o with _ | q
  exacts [(congrArg (· ∈ 𝓡) (funext fun s => (φ s).map_det B)).mp B.det.2, h.mul (fun i j => (congrArg (· ∈ 𝓡)
    (funext fun s => congrFun (congrFun ((φ s).map_adjugate B) i) j)).mp (B.adjugate i j).2) q.1 q.2]
theorem truncated_exp_add {Z Z' : complex_coordinate_condition D.n ℂ} (c : ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z) (t : ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z' = 0)
    (t' : ad D.L ℂ Z * ad D.L ℂ Z * ad D.L ℂ Z' = 0) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' :=
  (congrArg L.scaled_matrix_intertwining (L.ad_add_3 _ _)).trans (L.scaled_intertwining_add c t t')
theorem frame_endpoint_sub_ne_zero : D.e2 0 = 1 := by rw [IsHypersurfacePresentation.e2, L.ad_zero_2]; simp
theorem curve_point_vanishing_of_fiber_hypotheses (h : ad D.L ℝ e ^ 3 = 0) : ad D.L ℂ (block_mem_lie_algebra_iff e) * ad D.L ℂ (block_mem_lie_algebra_iff e) * ad D.L ℂ (block_mem_lie_algebra_iff e) = 0 := by
  have := congrArg ofRealHom.mapMatrix h
  rwa [map_pow, map_zero, pow_three', show ofRealHom.mapMatrix _ = _ from (L.ad_complexification e).symm] at this
theorem block_exponential_commute (h : ad D.L ℝ e ^ 3 = 0) (w z : ℂ) : D.e2 ((w + z) • block_mem_lie_algebra_iff e) = D.e2 (w • block_mem_lie_algebra_iff e) * D.e2 (z • block_mem_lie_algebra_iff e) := by
  rw [add_smul, truncated_exp_add] <;> simp only [L.ad_smul_of_comm_ring, smul_mul_smul_comm, curve_point_vanishing_of_fiber_hypotheses h, smul_zero, mul_comm w z]

variable (H : IrreducibleChartCriterion)
include H
theorem GermExpressionBound.eq (h : GermExpressionBound A y) (h' : GermExpressionBound A y') : y' = y := (((H.weighted_projectors_mul_inverse D).2.2 y h.1).2.2.2 1 y N.AnalyticDerivatives.identity_product_field_automorphism (N.AnalyticDerivatives.real_pair_one h.1)).1 _
  (h.to N.AnalyticDerivatives.identity_product_field_automorphism ((one_mul A).symm ▸ h'))
theorem germ_bound_at_point (h : y ∈ D.X) : GermExpressionBound (E D y * D.exi_101 D.y₀) y :=
  GermExpressionBound.trdeg_of_independent_coordinate_polynomials ⟨exists_bounded_polynomial_coefficients, projection_projection_eq_inter exists_bounded_polynomial_coefficients, 1, mul_one _⟩ (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber H.ch H.weighted_projectors_mul_inverse h).1 (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber H.ch H.weighted_projectors_mul_inverse h).2.1
theorem logarithmic_size_estimate (h : ad D.L ℝ e ^ 3 = 0) (m : x ∈ D.X) : real_pair_transform_condition D (D.e2 (block_mem_lie_algebra_iff e)) x (NormedSpace.exp (ad D.L ℝ e) *ᵥ x) :=
  (H.ev.2 D).2 e h ▸ analytic_matrix_data.AnalyticContinuity_5.real_pair_transform_of_mul_vec_mem ((L.exp_ad_preserves_locus D e).2 x m)
theorem exp_smul_is_automorphism (h : ad D.L ℝ e ^ 3 = 0) (w : ℂ) : ProductFieldAutomorphism D (D.e2 (w • block_mem_lie_algebra_iff e)) :=
  (H.weighted_projectors_mul_inverse D).1 _ (by rw [L.ad_smul_of_comm_ring, smul_pow, pow_three' (ad _ _ _), curve_point_vanishing_of_fiber_hypotheses h, smul_zero])
theorem exists_residue_specialization (h : ad D.L ℝ e ^ 3 = 0) {w : ℂ} (i : w.im = 0) (m : x ∈ D.X) : ∃ y, real_pair_transform_condition D (D.e2 (w • block_mem_lie_algebra_iff e)) x y :=
  ⟨_, (show block_mem_lie_algebra_iff (w.re • e) = w • block_mem_lie_algebra_iff e from funext fun k => (ofReal_mul _ _).trans (congrArg (· * _) (Complex.ext rfl i.symm))) ▸
    logarithmic_size_estimate H (by rw [L.ad_smul_of_comm_ring, smul_pow, h, smul_zero]) m⟩
theorem prime_quotient_substitution_relations (D : IsHypersurfacePresentation) : ∃ (n : ℕ) (K : auxiliary_matrix_minor n (Fin D.n × Fin D.n)) (pt : _ → complex_coordinate_condition D.n ℝ) (B : _ →L[ℂ] complex_coordinate_condition D.n ℂ),
    (∀ v ∈ K.Ω, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = B v ∧ ContinuousAt pt v) ∧ (∀ y ∈ D.X, ∃ v ∈ K.Ω, pt v = y) ∧
    ∀ A, (PairedRepresentationBounds K (assemble_coefficient_data A) → GermExpressionBound A (pt (K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (assemble_coefficient_data A))))) ∧ ∀ y, A * D.exi_101 D.y₀ = A → GermExpressionBound A y → PairedRepresentationBounds K (assemble_coefficient_data A) := by
  obtain ⟨c, -⟩ := H.matrix_reduction_of_auxiliary_bounds D
  have pm : ∀ v, D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := fun v => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have co : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v u => by rw [← (c.bij.2 _ (c.bij.1 v u).1).2.2, (c.bij.1 v u).2]
  obtain ⟨S, hS⟩ := (LinearMap.mulRight ℂ (D.exi_101 D.y₀) ∘ₗ L.matrix_to_derivation_polynomial D.L ℂ ∘ₗ c.B.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => c.op.2.2.2.1 ((GroupActions.inj exists_bounded_polynomial_coefficients (pm v) fun u w => by
      rw [← GroupActions.projection_eq_self_of_eigenvector w, mulVec_mulVec, show ad D.L ℂ (c.B *ᵥ v) * D.exi_101 D.y₀ = 0 from z, zero_mulVec]).trans (mulVec_zero _).symm))
  let K : auxiliary_matrix_minor c.N (Fin D.n × Fin D.n) := ⟨c.Ω, fun v q => (D.e2 (c.B *ᵥ v) * D.exi_101 D.y₀) q.1 q.2, LinearMap.toContinuousLinearMap
    (S ∘ₗ LinearMap.mulLeft ℂ (1 - D.exi_101 D.y₀ - D.pm D.y₀) ∘ₗ IsLinearMap.mk' (fun φ => of fun i j => φ (i, j)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
    ⟨c.op.1, c.op.2.1, c.op.2.2.1⟩, differentiable_pi.2 fun q v => AnalyticAt.differentiableAt ((N.AnalyticDerivatives.analytic_germ_iff_analytic_at.2
      ((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt v)).e2.mul (theta_conjugation_relation.const _) q.1 q.2), fun v =>
    (congrArg S (show _ * (_ * _) = ad D.L ℂ (c.B *ᵥ v) * _ from ext_iff_mulVec.2 fun u => by
      simp only [← mulVec_mulVec]; exact (GroupActions.quadratic_exp_projection_components (GroupActions.differential_height_of_fixed_vector exists_bounded_polynomial_coefficients (pm v)) (finite_family_element.differential_height_matrix_apply exists_bounded_polynomial_coefficients u)).2)).trans (LinearMap.congr_fun hS v)⟩
  refine ⟨_, K, c.pt, LinearMap.toContinuousLinearMap c.B.mulVecLin, fun v u => ⟨(c.bij.1 v u).1, co v u, (c.ana_103.1 v u).continuousAt⟩,
    fun y u => ⟨_, (c.bij.2 y u).1, (c.bij.2 y u).2.1⟩, fun A => ⟨fun ⟨n, v, u, k⟩ => ?_, fun y a ⟨m, b, u, k⟩ => ?_⟩⟩
  · replace n : (exists_computable_bound (D.exi_101 D.y₀) A).det ≠ 0 := n
    have := (germ_bound_at_point H (c.bij.1 v u).1).mul n
    rwa [E, co v u, show D.e2 _ * _ = (exists_computable_bound (D.exi_101 D.y₀) A).det⁻¹ • (A * adjugate (exists_computable_bound _ A)) from Matrix.ext fun i j => congrFun k (i, j),
      smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, inv_smul_smul₀ n, ← K.ana_103.2 v, k] at this
  have p := projection_projection_eq_inter (D := D) exists_bounded_polynomial_coefficients
  have d : (exists_computable_bound (D.exi_101 D.y₀) A).det ≠ 0 := (isUnit_det_of_right_inverse ((analytic_on_complex_ball.P.matrix_action_mul_eq_comp p A (u * E D y)).symm.trans (analytic_on_complex_ball.P.compression_eq_one (by
    rw [a, mul_assoc_of_mul_eq k, mul_assoc, mul_assoc, (analytic_on_complex_ball.P.annihilator_estimate_of_mem H.ch H.weighted_projectors_mul_inverse m).a, mul_assoc_of_mul_eq (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber H.ch H.weighted_projectors_mul_inverse m).2.2, p])))).ne_zero
  have e1 : E D y * D.exi_101 D.y₀ * exists_computable_bound (D.exi_101 D.y₀) A = A := by
    rw [exists_computable_bound, mul_assoc, mul_add, mul_sub, mul_one, p, sub_self, add_zero, mul_assoc, a, mul_assoc_of_mul_eq p, show D.exi_101 D.y₀ * A = (E D y)⁻¹ * A by
      rw [← b, mul_assoc_of_mul_eq (analytic_on_complex_ball.P.exists_coordinate_slice_degree_lt_three H.ch H.weighted_projectors_mul_inverse m), mul_assoc], mul_nonsing_inv_cancel_left _ _ (analytic_on_complex_ball.P.exists_chart_for_parameter_fiber H.ch H.weighted_projectors_mul_inverse m).1.1]
  refine ⟨d, _, (c.bij.2 y m).1, funext fun q => congrFun (congrFun (show D.e2 (c.B *ᵥ c.cd y) * D.exi_101 D.y₀ =
    (exists_computable_bound (D.exi_101 D.y₀) A).det⁻¹ • (A * adjugate (exists_computable_bound (D.exi_101 D.y₀) A)) from ?_) q.1) q.2⟩
  rw [(c.bij.2 y m).2.2, eq_inv_smul_iff₀ d, ← mul_one (D.e2 _ * _), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, e1]

theorem localized_indicator_weight_sub_eq : signed_level_modular_matrix_condition := fun D e h x hx b w i x' hx' => by
  rcases i.eq_or_lt with i | i
  · exact exists_residue_specialization H h i.symm hx'
  obtain ⟨n, K, pt, B, d1, d2, d3⟩ := prime_quotient_substitution_relations H D
  obtain ⟨v₀, m₀, rfl⟩ := d2 x hx
  obtain ⟨v, m, rfl⟩ := d2 x' hx'
  have k : ∀ v ∈ K.Ω, ∀ w : ℂ, PairedRepresentationBounds K (assemble_coefficient_data (D.e2 (w • block_mem_lie_algebra_iff e) * (D.e2 (B v) * D.exi_101 D.y₀))) ↔ ∃ y, real_pair_transform_condition D (D.e2 (w • block_mem_lie_algebra_iff e)) (pt v) y := fun v u w =>
    have s : GermExpressionBound (D.e2 (B v) * D.exi_101 D.y₀) (pt v) := (d1 v u).2.1 ▸ germ_bound_at_point H (d1 v u).1
    ⟨fun a => ⟨_, s.to (exp_smul_is_automorphism H h w) ((d3 _).1 a)⟩, fun ⟨y, t⟩ => (d3 _).2 y (by rw [mul_assoc, mul_assoc, projection_projection_eq_inter exists_bounded_polynomial_coefficients]) (s.trdeg_of_independent_coordinate_polynomials (exp_smul_is_automorphism H h w) t)⟩
  have := paired_representation_bounds_transport (f := fun q => assemble_coefficient_data (D.e2 ((q.2 - I) • block_mem_lie_algebra_iff e) * (D.e2 (B q.1) * D.exi_101 D.y₀))) (assembled_coeff_mem_subalgebra ((local_section_family_1.e2 fun i => mul_mem
    (sub_mem snd_mem_analytic_family ((analytic_family_algebra _).algebraMap_mem I)) ((analytic_family_algebra _).algebraMap_mem _)).mul ((local_section_family_1.e2 fun i => comp_fst_mem_analytic_family fun v _ =>
      analyticAt_pi_iff.1 (B.analyticAt v) i).mul (theta_conjugation_relation.const _)))) (fun v u τ t => (k v u _).2 (exists_residue_specialization H h (sub_eq_zero.2 t) (d1 v u).1)) m₀
    (fun τ t => (k _ m₀ _).2 (b _ (sub_nonneg.2 t))) v m (w + I) (lt_add_of_pos_left _ i)
  exact (k v m w).1 (by simpa only [add_sub_cancel_right] using this)

theorem periodic_germ_estimate (h : ad D.L ℝ e ^ 3 = 0) {m : ℂ → transform_compatible D.n ℂ} {C : ℝ} {k : ℕ} (a : ∀ z ∈ bounded_field_representation, (∀ i j, DifferentiableAt ℂ (m · i j) z) ∧
      m (z + 1) = m z ∧ m z * D.exi_101 D.y₀ = m z ∧ ∃ y, GermExpressionBound (D.e2 (z • block_mem_lie_algebra_iff e) * m z) y)
    (transfer_invariant_valuation_predicate : ∀ z : ℂ, 0 < z.im → ∀ i j, ‖m z i j‖ ≤ C * Real.exp (k * z.im)) : AlgebraicCoordinateData e ∧ ∃ β : ℂ → complex_coordinate_condition D.n ℝ, Set.MapsTo β block_fractional_action D.X ∧
      AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) block_fractional_action ∧ ∀ z ∈ bounded_field_representation, GermExpressionBound (m z) (β (qParam 1 z)) := by
  obtain ⟨n, K, pt, B, d1, -, d3⟩ := prime_quotient_substitution_relations H D
  choose M scaled_different_family leibniz_defect_le_1 using fun i j => filtered_independent_frame (f := fun z => qParam 1 z ^ k * m z i j) (C := C)
    (fun z u => ((differentiable_qParam z).pow k).mul ((a z u).1 i j)) (fun z u => by
      rw [(a z u).2.1, qParam, qParam, mul_add, add_div, exp_add, ofReal_one, mul_one, div_one (2 * π * I), exp_two_pi_mul_I, mul_one])
    fun z u => by
      rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show _ ≤ -(k * z.im) from ?_)) (norm_nonneg _)).trans ?_
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi]) k.cast_nonneg
      · rw [Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]; exact transfer_invariant_valuation_predicate z u i j
  have q0 : ∀ z, qParam 1 z ^ k ≠ 0 := fun z => pow_ne_zero k (exp_ne_zero _)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ × ℂ → _ → ℂ, (∀ o, (f · o) ∈ analytic_family_algebra block_fractional_action) ∧ ∀ z ∈ bounded_field_representation, ∀ w, f (qParam 1 z, w) = assemble_coefficient_data (qParam 1 z ^ k • (D.e2 (w • block_mem_lie_algebra_iff e) * m z)) :=
    ⟨fun q => assemble_coefficient_data (D.e2 (q.2 • block_mem_lie_algebra_iff e) * of fun i j => M i j q.1), assembled_coeff_mem_subalgebra ((local_section_family_1.e2 fun i => mul_mem snd_mem_analytic_family ((analytic_family_algebra _).algebraMap_mem _)).mul
      fun i j => comp_fst_mem_analytic_family (scaled_different_family i j)), fun z u w => congrArg assemble_coefficient_data ((congrArg (D.e2 (w • block_mem_lie_algebra_iff e) * ·) (show _ = qParam 1 z ^ k • m z from
        Matrix.ext fun i j => leibniz_defect_le_1 i j z u)).trans (mul_smul_comm _ _ (m z)))⟩
  have g1 : ∀ z ∈ bounded_field_representation, ∀ w, (∀ x ∈ D.X, ∃ y, real_pair_transform_condition D (D.e2 ((w - z) • block_mem_lie_algebra_iff e)) x y) → PairedRepresentationBounds K (f (qParam 1 z, w)) := fun z u w t => by
    obtain ⟨y, s⟩ := (a z u).2.2.2
    obtain ⟨y', t⟩ := t y s.1
    have := (s.trdeg_of_independent_coordinate_polynomials (exp_smul_is_automorphism H h _) t).smul (q0 z)
    rw [← mul_assoc, ← block_exponential_commute h, sub_add_cancel] at this
    rw [f2 z u w]
    exact (d3 _).2 y' (by rw [smul_mul_assoc, mul_assoc, (a z u).2.2.1]) this
  obtain ⟨F, constraint_indicator_product, joint_observable_filtration⟩ := exists_analytic_extension_3 f1 fun z u w i => g1 z u w fun x => exists_residue_specialization H h (sub_eq_zero.2 i)
  have g2 : ∀ z ∈ bounded_field_representation, ∀ w, PairedRepresentationBounds K (F (qParam 1 z, w)) → GermExpressionBound (D.e2 (w • block_mem_lie_algebra_iff e) * m z) (pt (K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (F (qParam 1 z, w))))) := fun z u w s => by
    obtain ⟨t, t0, exists_unique_adic_variable_lift⟩ := (constraint_indicator_product _ (ex_mem_closed_unit_ball.2 u) w).2 (exp_ne_zero _)
    rw [exists_unique_adic_variable_lift, f2 z u] at s ⊢
    have := ((d3 _).1 ((paired_bounds_smul_iff t0).1 s)).smul (inv_ne_zero (q0 z))
    rwa [inv_smul_smul₀ (q0 z), ← factorial_bound_smul t0] at this
  have lift_compatibility_of_intertwining : ∀ w, ∀ x ∈ block_fractional_action, PairedRepresentationBounds K (F (x, w)) → K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (F (x, w))) ∈ K.Ω ∧ AnalyticAt ℂ (fun x => K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (F (x, w)))) x := fun w x u s =>
    ⟨s.2.elim fun v t => by rw [← t.2, K.ana_103.2]; exact t.1, (K.Λ.analyticAt _).comp (f := fun x => sum_sq_norm_inner_matrix_mul_vec_eq (F (x, w)))
      (analytic_at_normalization (f := fun x => F (x, w)) ((constraint_indicator_product x u w).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) s.1)⟩
  have h0 : ∀ w : ℂ, 0 ≤ w.im → w ∈ bounded_field_representation := fun w u => lt_of_lt_of_le (by norm_num) u
  have m0 : (0 : ℂ) ∈ block_fractional_action := mem_ball_self (Real.exp_pos _)
  have level_subgroup_of_matrix_and_polynomial : ∀ w ∈ bounded_field_representation, ∀ᶠ x in 𝓝 0, PairedRepresentationBounds K (F (x, w)) := fun w u => mem_of_superset (ball_mem_nhds 0 (norm_pos_iff.2 (exp_ne_zero _)))
    fun x v => joint_observable_filtration w u x (mem_ball_zero_iff.1 v)
  have polynomial_bound_of_joint_filtration := fun w u => lift_compatibility_of_intertwining w 0 m0 (level_subgroup_of_matrix_and_polynomial w u).self_of_nhds
  have determinant_bounds_of_local_subgroups : ∀ w ∈ bounded_field_representation, Tendsto (fun x => pt (K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (F (x, w))))) (𝓝[≠] 0) (𝓝 (pt (K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (F (0, w)))))) := fun w u =>
    ((d1 _ (polynomial_bound_of_joint_filtration w u).1).2.2.tendsto.comp (polynomial_bound_of_joint_filtration w u).2.continuousAt).mono_left nhdsWithin_le_nhds
  have continuous_polynomial_of_lie_reduction : ∀ z ∈ bounded_field_representation, PairedRepresentationBounds K (F (qParam 1 z, 0)) → GermExpressionBound (m z) (pt (K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (F (qParam 1 z, 0))))) := fun z u s => by
    simpa only [zero_smul, frame_endpoint_sub_ne_zero, one_mul] using g2 z u 0 s
  have zero_free_polydisc_iff_ring_bifiltration : AlgebraicCoordinateData e := localized_indicator_weight_sub_eq H D e h _ (d1 _ (polynomial_bound_of_joint_filtration 0 (h0 0 le_rfl)).1).1 fun w i => ⟨_, real_pair_of_tendsto (determinant_bounds_of_local_subgroups 0 (h0 0 le_rfl)) (determinant_bounds_of_local_subgroups w (h0 w i))
    (d1 _ (polynomial_bound_of_joint_filtration w (h0 w i)).1).1 (eventually_nhdsWithin_iff.2 (((level_subgroup_of_matrix_and_polynomial 0 (h0 0 le_rfl)).and ((level_subgroup_of_matrix_and_polynomial w (h0 w i)).and
      (isOpen_ball.mem_nhds m0))).mono fun x u v => by
        obtain ⟨z, hz, rfl⟩ := exists_theta_mem_mul_with_smul_identity u.2.2 v
        exact (continuous_polynomial_of_lie_reduction z hz u.1).to (exp_smul_is_automorphism H h w) (g2 z hz w u.2.1)))⟩
  have matrix_bound_of_auxiliary_estimates : ∀ x ∈ block_fractional_action, PairedRepresentationBounds K (F (x, 0)) := fun x u => (lt_or_ge ‖x‖ ‖qParam 1 0‖).elim (joint_observable_filtration 0 (h0 0 le_rfl) x) fun v => by
    obtain ⟨z, hz, rfl⟩ := exists_theta_mem_mul_with_smul_identity u (norm_pos_iff.1 ((norm_pos_iff.2 (exp_ne_zero _)).trans_le v))
    obtain ⟨t, t0, exists_unique_adic_variable_lift⟩ := (constraint_indicator_product _ u 0).2 (exp_ne_zero _)
    rw [exists_unique_adic_variable_lift]
    exact (paired_bounds_smul_iff t0).2 (g1 z hz 0 (zero_free_polydisc_iff_ring_bifiltration _ (sub_nonneg.2 (conjugate_diagonal_quadratic_le.1 v))))
  exact ⟨zero_free_polydisc_iff_ring_bifiltration, fun x => pt (K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (F (x, 0)))), fun x u => (d1 _ (lift_compatibility_of_intertwining 0 x u (matrix_bound_of_auxiliary_estimates x u)).1).1, fun x u =>
    ((B.analyticAt _).comp (lift_compatibility_of_intertwining 0 x u (matrix_bound_of_auxiliary_estimates x u)).2).congr (mem_of_superset (isOpen_ball.mem_nhds u) fun x u =>
      (d1 _ (lift_compatibility_of_intertwining 0 x u (matrix_bound_of_auxiliary_estimates x u)).1).2.1.symm), fun z u => continuous_polynomial_of_lie_reduction z u (matrix_bound_of_auxiliary_estimates _ (ex_mem_closed_unit_ball.2 u))⟩
end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticDifferentiation_6
