import P.DifferenceEqSumSelfPairings_M98672
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.H
open Matrix Complex Filter Topology Sym_100.B finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition finite_scale_index.holds_after_finite_extension.AnalyticMap_3 finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1
open holds_after_finite_extension (HomogeneousConePresentation)
open analytic_on_complex_ball (SeparatingPolynomialData finite_family_type)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at matrix_condition_mul_1 automorphism_preserves_form)
open analytic_on_complex_ball.Y (transform_point chosen_value_spec eventually_analytic_orbit_relation symplectic_transform_formula action_iff_mul_action norm_ex_div_two_mul)
open SiegelGeometry (ex)
open scoped N.monodromy_comparison_condition
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℂ} {M k : ℕ}

theorem corrected_block_apply : Lie.bounded_convex_lie_chart_laws := L.lie_norm_bound
theorem conjugate_commutation_criterion : Lie.matrix_extension_property := L.lie_matrix_norm_bound
theorem matrix_lattice_of_coprime_level : finite_family_type := analytic_on_complex_ball.Y.matrix_lattice_of_coprime_level exi_103 weighted_projectors_mul_inverse permuted_coordinate_valuation_gap common_zero_iff_of_span_eq
theorem has_deriv_at_matrix_mul_vec (A : transform_compatible D.n ℂ) {Y : ℝ → complex_coordinate_condition D.n ℂ} {Y' : complex_coordinate_condition D.n ℂ} (h : HasDerivAt Y Y' 0) : HasDerivAt (fun t => A *ᵥ Y t) (A *ᵥ Y') 0 :=
  ((LinearMap.toContinuousLinearMap A.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
theorem differentiate_ad_eigenvector {Y W : ℝ → complex_coordinate_condition D.n ℂ} {Y' W' u : complex_coordinate_condition D.n ℂ} (a : HasDerivAt Y Y' 0) (b : HasDerivAt W W' 0) (hy : y ∈ D.X) (z : Y 0 = block_mem_lie_algebra_iff y)
    (r : ∀ᶠ t in 𝓝 0, ad D.L ℂ (Y t) *ᵥ W t = I • W t) (e : ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ u = I • u) : killing_pairing_ne_zero D u W' = 0 := by
  have d : HasDerivAt (fun t => ad D.L ℂ (Y t) *ᵥ W t) (ad D.L ℂ (Y 0) *ᵥ W' + ad D.L ℂ Y' *ᵥ W 0) 0 := by
    simp only [ad, sum_mulVec, smul_mulVec, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 a i).fun_smul (has_deriv_at_matrix_mul_vec _ b)
  have k := congrArg (killing_pairing_ne_zero D u) (d.unique ((b.fun_const_smul I).congr_of_eventuallyEq r))
  have tendsto_inv_pow_at_top_zero := r.self_of_nhds
  rw [z] at tendsto_inv_pow_at_top_zero k
  have z' : ad D.L ℂ (W 0) *ᵥ u = 0 := wei_121 (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain hy)) (shift tendsto_inv_pow_at_top_zero) e
  rw [ad_mul_vec_eq_neg_swap Y'] at k
  simp only [map_add, map_neg, map_smul, killing_pairing_ad_skew, z', e, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at k
  linear_combination (I / 2) * k + killing_pairing_ne_zero D u W' * I_mul_I
theorem det_eq_zero_of_common_direction {N : ℕ} {x : Fin (N + 1) → ℂ} {l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {n : Fin N → ℂ} {μ : ℂ} (z : n ≠ 0)
    (h : ∀ i, l i n = x i * μ) : (exists_auxiliary_polynomial_degree_bound x l).det = 0 :=
  exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-μ) n, fun e => z (funext fun p => congrFun e p.succ), funext fun i => by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change x i * -μ + ∑ p, l i (Pi.single p 1) * n p = 0
    rw [mul_neg, ← h, neg_add_eq_zero]
    conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)⟩

variable (c : HomogeneousConePresentation D)
def complex_parameter_condition_1 (f : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ :=
  (exists_auxiliary_polynomial_degree_bound (fun i => f i y) fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y)).det
theorem differentiable_at_chart_point {f : complex_coordinate_condition D.n ℝ → ℂ} (h : D.DifferentiablePointGerm f) {v : Fin c.N → ℂ} (m : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => f (c.pt v)) v :=
  ((analytic_on_complex_ball.P.pull_differentiable_germ_iff c).1 h).differentiableAt (c.op.1.mem_nhds m)
section
variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω) (a : ProductFieldAutomorphism D g) {φ : (Fin c.N → ℂ) → Fin c.N → ℂ} (d : DifferentiableAt ℂ φ v)
  (t : ∀ᶠ x in 𝓝 v, φ x ∈ c.Ω ∧ real_pair_transform_condition D g (c.pt x) (c.pt (φ x)))
include h a d t
theorem inverse_jacobian_det_mul_det : D.automorphy_factor_pow_ne_zero_and_continuous g (c.pt v) * (LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap).det = 1 := by
  obtain ⟨m1, t0⟩ := t.self_of_nhds
  generalize hA : LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap = A
  have e2 : ∀ u w, D.complex_structure_intertwine (c.pt (φ v)) *ᵥ u = I • u →
      killing_pairing_ne_zero D u (block_mem_lie_algebra_iff (fderiv ℝ c.pt (φ v) (A *ᵥ w))) = killing_pairing_ne_zero D u (g *ᵥ block_mem_lie_algebra_iff (fderiv ℝ c.pt v w)) := fun u w e => by
    have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have x : HasDerivAt (fun t : ℝ => block_mem_lie_algebra_iff (c.pt (v + t • w))) (block_mem_lie_algebra_iff (fderiv ℝ c.pt v w)) 0 :=
      (LinearMap.toContinuousLinearMap (complexify_coordinates D.n)).hasFDerivAt.comp_hasDerivAt 0
        ((c.ana_103.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
    have y : HasDerivAt (fun t : ℝ => block_mem_lie_algebra_iff (c.pt (φ (v + t • w)))) (block_mem_lie_algebra_iff (fderiv ℝ c.pt (φ v) (A *ᵥ w))) 0 := by
      rw [← hA, LinearMap.toMatrix'_mulVec]
      exact (LinearMap.toContinuousLinearMap (complexify_coordinates D.n)).hasFDerivAt.comp_hasDerivAt 0
        (((c.ana_103.1 _ m1).differentiableAt.hasFDerivAt.comp v (d.hasFDerivAt.restrictScalars ℝ)).comp_hasDerivAt_of_eq 0 l (by simp))
    rw [← sub_eq_zero, ← map_sub]
    refine differentiate_ad_eigenvector y (y.fun_sub (has_deriv_at_matrix_mul_vec g x)) t0.1 (by simp) (((show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by
      simpa using l.continuousAt.tendsto).eventually t).mono fun s q => ?_) e
    have := complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain q.2.1) (block_mem_lie_algebra_iff (c.pt (φ (v + s • w))) - g *ᵥ block_mem_lie_algebra_iff (c.pt (v + s • w)))
    rwa [q.2.2] at this
  have spe_100 : ∀ η w, D.complex_structure_intertwine D.y₀ *ᵥ η = I • η →
      killing_pairing_ne_zero D (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = killing_pairing_ne_zero D η (c.B *ᵥ w) := fun η w e => by
    have f := valuation_comparison_of_linear_forms c corrected_block_apply conjugate_commutation_criterion h e
    have f1 := congrArg (· *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (analytic_on_complex_ball.P.aeval_preserves_congruence (c.bij.1 v h).1 a t0).a
    simp only [← mulVec_mulVec, projection_eq_self_of_eigenvector f] at f1
    have f2 := complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain t0.1) (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η)
    rw [f1] at f2
    have p := exi_114 c corrected_block_apply conjugate_commutation_criterion m1 f2 (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := wei_121 (E := (D.complex_structure_intertwine D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) local_polynomial
      (mem_of_coordinate_extension D.mem) (shift (complex_structure_basis_mul_vec c v)) (complex_structure_basis_mul_vec c w)
    have z' : ∀ x, killing_pairing_ne_zero D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killing_pairing_ad_skew, z, map_zero]
    rw [e2 _ _ f2, pairing_matrix_transform, automorphism_preserves_form a, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((exi_114 c corrected_block_apply conjugate_commutation_criterion h f w).symm.trans p)]
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * R = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := is_unit_of_specialized_block_matrix c corrected_block_apply conjugate_commutation_criterion x
    rw [hR, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : R * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hR, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * R)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.exi_101 D.y₀ * g * D.e2 (c.B *ᵥ v) * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀))ᵀ * scaled_mul_mem_filtration D.L ℂ *
      (1 + c.B * ((A - 1) * R)) = scaled_mul_mem_filtration D.L ℂ := exists_endomorphism_of_transcendence_basis fun u x => by
    have b : ∀ s w, killing_pairing_ne_zero D (D.exi_101 D.y₀ *ᵥ s) (c.B *ᵥ w) = killing_pairing_ne_zero D s (c.B *ᵥ w) := fun s w => by
      rw [← pairing_projection_adjoint, negative_eigenvector_fixed_by_projection (complex_structure_basis_mul_vec c w)]
    have a := spe_100 _ (R *ᵥ x) (complex_structure_mul_projection D.mem u)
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
theorem chart_derivative_relation {f : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ} (hf : ∀ i, D.DifferentiablePointGerm (f i)) {H : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ}
    {l : Fin (c.N + 1) → (Fin c.N → ℂ) →L[ℂ] ℂ} (b : ∀ i, HasFDerivAt (H i) (l i) v)
    (e : ∀ i, ∀ᶠ x in 𝓝 v, f i (c.pt (φ x)) = D.automorphy_factor_pow_ne_zero_and_continuous g (c.pt x) ^ k * H i x) :
    complex_parameter_condition_1 c f (c.pt (φ v)) = D.automorphy_factor_pow_ne_zero_and_continuous g (c.pt v) ^ ((c.N + 1) * k + 1) * (exists_auxiliary_polynomial_degree_bound (fun i => H i v) l).det := by
  have m := t.self_of_nhds.1
  have q := wronskian_mul_common_factor (x := fun i => H i v) (x' := fun i => f i (c.pt (φ v))) (l := l)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (φ v)) (μ := fderiv ℂ (fun v => D.automorphy_factor_pow_ne_zero_and_continuous g (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap) (fun i => (e i).self_of_nhds) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) v (differentiable_at_chart_point c (hf i) m).hasFDerivAt d.hasFDerivAt).unique
        ((((differentiable_at_chart_point c (analytic_on_complex_ball.P.automorphy_factor_mem common_zero_iff_of_span_eq g).1 h).fun_pow k).hasFDerivAt.mul (b i)).congr_of_eventuallyEq (e i)))
  rw [complex_parameter_condition_1, (c.bij.1 _ m).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc, ← q, mul_left_comm, inverse_jacobian_det_mul_det c h a d t, mul_one]
end
theorem exists_integral_curve_on_compact (a : D.CompactDomainData) (j : Fin a.m) : ∃ φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
    AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ real_pair_transform_condition D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p)) := by
  obtain ⟨F, -, hF⟩ := left c
  have a0 : ∀ v, ProductFieldAutomorphism D (D.e2 (c.B *ᵥ v)) := fun v => (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ base_point_mem_1).2.1 _ (negative_eigenvector_fixed_by_projection (complex_structure_basis_mul_vec c v)))
  refine ⟨fun p => F (D.co D.y₀ (transform_point D.y₀ (G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)))), fun p z m => ?_⟩
  obtain ⟨y, t⟩ := exists_real_pair_transform_1 (c.bij.1 _ m).1 (a := a) (single_one_nonneg j) p.1 z
  have t' := (action_iff_mul_action weighted_projectors_mul_inverse base_point_mem_1 (a0 p.2) (lower_right_block c m ▸ (((exi_103 D).1 _ base_point_mem_1).2 _ (c.bij.1 _ m).1).2.1) (product_automorphism_of_fixed_vectors _ _ _)).1 t
  refine ⟨((LinearMap.toContinuousLinearMap F).analyticAt _).comp (eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap base_point_mem_1
    (G := fun p : ℂ × (Fin c.N → ℂ) => G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)) (theta_conjugation_relation.mul
      (fun i l => AnalyticAt.comp (g := fun ζ => G a (Pi.single j 1) ζ i l) (analytic_at_parametric_map _ _ _ i l) analyticAt_fst)
      (local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp analyticAt_snd))))
    (fun q => matrix_condition_mul_1 (product_automorphism_of_fixed_vectors _ _ _) (a0 _)) t').2.2, ?_⟩
  beta_reduce
  rw [symplectic_transform_formula weighted_projectors_mul_inverse base_point_mem_1 (matrix_condition_mul_1 (product_automorphism_of_fixed_vectors _ _ _) (a0 _)) t', hF y t.1, (c.bij.2 y t.1).2.1]
  exact ⟨(c.bij.2 y t.1).1, t⟩
theorem exists_analytic_local_transform {a : D.CompactDomainData} {j : Fin a.m} {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ}
    (hφ : ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
      AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ real_pair_transform_condition D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p))) :
    φ (0, v) = v ∧ ∃ n, n ≠ 0 ∧ HasDerivAt (fun ζ : ℂ => φ (ζ, v)) n 0 := by
  have hx := (c.bij.1 v h).1
  have r : ∀ u : ℝ, c.pt (φ (u, v)) = coordinate_matrix_linear_map_2 (u • projective_line_zero_count (a.N j)) *ᵥ c.pt v := fun u => by
    rw [← linear_combination_single, ← symplectic_transform_formula weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors _ _ _) (trace_eq_sum_real_embeddings a _ hx u), symplectic_transform_formula weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors _ _ _) (hφ (u, v) le_rfl h).2.2]
  have tendsto_inv_pow_at_top_zero : φ (0, v) = v := by
    rw [← (c.bij.1 _ (hφ (0, v) le_rfl h).2.1).2, show c.pt (φ (0, v)) = _ from r 0, coordinate_matrix_mul_vec_expansion]
    simp [(c.bij.1 v h).2]
  have n := ((hφ (0, v) le_rfl h).1.comp (f := fun ζ : ℂ => (ζ, v)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  generalize deriv (φ ∘ fun ζ : ℂ => (ζ, v)) 0 = n' at n
  refine ⟨tendsto_inv_pow_at_top_zero, n', fun e => bracket_ne_zero a hx j ?_, n⟩
  have n1 : HasDerivAt (fun u : ℝ => φ (u, v)) n' 0 := hasDerivAt_pi.2 fun l => (hasDerivAt_pi.1 n l).comp_ofReal (z := 0)
  have b := (c.ana_103.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 n1 tendsto_inv_pow_at_top_zero.symm
  rw [e, map_zero] at b
  simp only [Function.comp_def, r, coordinate_matrix_mul_vec_expansion, smul_lie, lie_smul] at b
  simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_smul
    ((hasDerivAt_id' (0 : ℝ)).smul_const _)).fun_const_smul _)).unique b
omit c in
theorem analytic_limit_linear_relation {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Θ : Fin (N + 1) → E → ℂ} {p : ℝ → E} {p₀ : E}
    (A : (Fin N → ℂ) →L[ℂ] E) (a : ∀ i, AnalyticAt ℂ (Θ i) p₀) (l : Tendsto p atTop (𝓝 p₀))
    (z : (exists_auxiliary_polynomial_degree_bound (fun i => Θ i p₀) fun i => (fderiv ℂ (Θ i) p₀).comp A).det = 0) :
    Tendsto (fun t => (exists_auxiliary_polynomial_degree_bound (fun i => Θ i (p t)) fun i => (fderiv ℂ (Θ i) (p t)).comp A).det) atTop (𝓝 0) := by
  rw [← z]
  exact (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => Fin.cases
    ((a i).continuousAt.tendsto.comp l) (fun s => ((a i).fderiv.continuousAt.clm_apply
      (continuousAt_const (y := A (Pi.single s 1)))).tendsto.comp l) s)

set_option maxHeartbeats 800000 in
theorem eventually_one_le_weighted_norm_sq (M0 : 0 < M) {f : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ} (hf : ∀ i, D.OrthogonalTripotentDecomposition M k (f i)) : SeparatingPolynomialData D ((c.N + 1) * k + 1) (complex_parameter_condition_1 c f) := by
  intro a x hx j y hy
  obtain ⟨η, eta_pos, O, h_loc_24446, o', -, H⟩ := matrix_lattice_of_coprime_level D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  choose Θ a1 a2 _ using fun i => H k (f i) (hf i)
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx).1, (c.bij.2 x hx).2.1⟩
  obtain ⟨φ, hφ⟩ := exists_integral_curve_on_compact c a j
  obtain ⟨B, hB⟩ : ∃ B : (Fin c.N → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ, ∀ x, B x = c.B *ᵥ x := ⟨LinearMap.toContinuousLinearMap c.B.mulVecLin, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ → Fin a.m → ℂ, ∀ ζ, q ζ = fun l => ex (Pi.single (M := fun _ => ℂ) j ζ l / (2 * M)) := ⟨_, fun _ => rfl⟩
  obtain ⟨q₀, h0⟩ : ∃ q₀ : Fin a.m → ℂ, ∀ l, q₀ l = if l = j then 0 else 1 := ⟨_, fun _ => rfl⟩
  have distinguished_relation_term_1 : B v ∈ O := o' ⟨_, rfl, (lower_right_block c h).trans (hB v).symm⟩
  have h_loc_21389 : ∀ᶠ x in 𝓝 v, x ∈ c.Ω ∧ B x ∈ O := (c.op.1.eventually_mem h).and ((B.continuous.tendsto v).eventually (h_loc_24446.eventually_mem distinguished_relation_term_1))
  have is_term_sum : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ l, -η < (Pi.single (M := fun _ => ℂ) j ζ l).im := fun ζ z l => by
    by_cases e : l = j
    · rw [e, Pi.single_eq_same]; linarith
    · simp [e, eta_pos]
  replace a2 : ∀ i x, x ∈ c.Ω ∧ B x ∈ O → ∀ ζ y, 0 ≤ ζ.im → real_pair_transform_condition D (G a (Pi.single j 1) ζ) (c.pt x) y →
      f i y = D.automorphy_factor_pow_ne_zero_and_continuous (G a (Pi.single j 1) ζ) (c.pt x) ^ k * Θ i (q ζ, B x) := fun i x m ζ y z t => by
    rw [single_coordinate_evaluation] at t ⊢
    rw [← a2 i _ (c.bij.1 x m.1).1 (by rw [lower_right_block c m.1, ← hB]; exact m.2) _ y (is_term_sum ζ z) t, lower_right_block c m.1, hq, hB, mul_comm]
  have m0 : q₀ ∈ Metric.ball 0 (Real.exp (Real.pi * η / M)) := Metric.closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by rw [h0]; split_ifs <;> simp))
  have lq : ∀ u : ℝ, Tendsto (fun t : ℝ => q (I * t + u)) atTop (𝓝 q₀) := fun u => tendsto_pi_nhds.2 fun l => by
    simp only [hq, h0]
    split_ifs with e
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_ex_div_two_mul M0, e, Pi.single_eq_same, add_im, I_mul_im, ofReal_re, ofReal_im, add_zero]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    · simp [e, ex]
  have analytic_at_of_local_condition := lq 0
  simp only [ofReal_zero, add_zero] at analytic_at_of_local_condition
  have it : ∀ t : ℝ, 0 ≤ t → 0 ≤ (I * t).im := fun t h => by simpa using h
  have fd : ∀ i, ∀ r ∈ Metric.ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)), HasFDerivAt (fun x => Θ i (r, B x))
      ((fderiv ℂ (Θ i) (r, B v)).comp ((0 : _ →L[ℂ] _).prod B)) v := fun i r m =>
    HasFDerivAt.comp (g := Θ i) v (a1 i _ ⟨m, distinguished_relation_term_1⟩).differentiableAt.hasFDerivAt ((hasFDerivAt_const r v).prodMk B.hasFDerivAt)
  have z : (exists_auxiliary_polynomial_degree_bound (fun i => Θ i (q₀, B v)) fun i => (fderiv ℂ (Θ i) (q₀, B v)).comp ((0 : _ →L[ℂ] _).prod B)).det = 0 := by
    obtain ⟨tendsto_inv_pow_at_top_zero, n', n0, n⟩ := exists_analytic_local_transform c h hφ
    have μ := ((analytic_at_automorphy_factor a (Pi.single j 1) 1 (c.pt v) 0).differentiableAt.fun_pow k).hasDerivAt
    have n1 := n.continuousAt.tendsto.comp (continuous_ofReal.tendsto 0)
    rw [tendsto_inv_pow_at_top_zero] at n1
    refine det_eq_zero_of_common_direction n0 fun i => ((((fd i _ m0).comp_hasDerivAt_of_eq 0 n tendsto_inv_pow_at_top_zero.symm).comp_ofReal
      (z := 0)).unique (((μ.const_mul _).comp_ofReal (z := 0)).congr_of_eventuallyEq ((n1.eventually h_loc_21389).mono fun u m => ?_)))
    replace m : φ (u, v) ∈ c.Ω ∧ B (φ (u, v)) ∈ O := m
    refine tendsto_nhds_unique_of_eventuallyEq ((a1 i (q₀, B (φ (u, v))) ⟨m0, m.2⟩).continuousAt.tendsto.comp
      (analytic_at_of_local_condition.prodMk_nhds tendsto_const_nhds)) (((a1 i (q₀, B v) ⟨m0, distinguished_relation_term_1⟩).continuousAt.tendsto.comp
        ((lq u).prodMk_nhds tendsto_const_nhds)).mul_const _) ((eventually_ge_atTop 0).mono fun t t0 => ?_)
    have t1 := (hφ (u, v) le_rfl h).2.2
    have t2 := (hφ (I * t, _) (it t t0) m.1).2.2
    have matrix_submodule_bound_combined := (action_iff_mul_action weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors _ _ _) t1 (product_automorphism_of_fixed_vectors _ _ _)).1 t2
    rw [← translate_eq_phase_mul] at matrix_submodule_bound_combined
    have e := (a2 i _ m _ _ (it t t0) t2).symm.trans (a2 i v ⟨h, distinguished_relation_term_1⟩ _ _ (by simpa using t0) matrix_submodule_bound_combined)
    rw [translate_eq_phase_mul, automorphy_factor_mul_of_mem hx t1, mul_pow, mul_assoc] at e
    simpa only [one_mul, mul_comm, Function.comp] using mul_left_cancel₀ (pow_ne_zero _ (cocycle_eval_ne_zero t1.1 t2)) e
  refine (analytic_limit_linear_relation _ (fun i => a1 i _ ⟨m0, distinguished_relation_term_1⟩) (analytic_at_of_local_condition.prodMk_nhds tendsto_const_nhds) z).congr' ((eventually_ge_atTop 0).mono fun t t0 => ?_)
  have t1 := hφ (I * t, v) (it t t0) h
  have w := chart_derivative_relation c h (product_automorphism_of_fixed_vectors a (Pi.single j 1) (I * t)) (φ := fun x => φ (I * t, x)) (k := k)
    (t1.1.comp (f := fun x => (I * t, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    (h_loc_21389.mono fun x m => (hφ (I * t, x) (it t t0) m.1).2) (fun i => (hf i).1.1) (fun i => fd i _ (hq _ ▸ analytic_on_complex_ball.Y.exp_div_mem_ball M0 (is_term_sum _ (it t t0))))
    fun i => h_loc_21389.mono fun x m => a2 i x m _ _ (it t t0) (hφ (I * t, x) (it t t0) m.1).2.2
  beta_reduce
  rw [← symplectic_transform_formula weighted_projectors_mul_inverse hx (analytic_on_complex_ball.Y.product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) (hy t t0), ← single_coordinate_evaluation, symplectic_transform_formula weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors _ _ _) t1.2.2, w,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (cocycle_eval_ne_zero hx t1.2.2))]

end finite_scale_index.polynomial_differentiation_condition_1.H
