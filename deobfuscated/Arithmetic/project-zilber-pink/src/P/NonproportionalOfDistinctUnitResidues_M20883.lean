import P.EventuallyOneLeWeightedNormSq_M44978
import P.ExistsBoundedMetricExtension_M93955
import P.ValuationCriterionOfAuxiliaryHypothese_M40387
import P.FilterTopologyCondition_M86483

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.H
open Matrix Complex Filter Topology
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter smooth_continuity_condition_2 differential_height_family_condition has_normalized_inverse_data SeparatingPolynomialData)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at)
open analytic_on_complex_ball.Y (transform_point chosen_value_spec eventually_analytic_orbit_relation symplectic_transform_formula action_iff_mul_action product_automorphism_of_coordinates exponential_coordinate_norm_bound e_two_zero automorphy_factor_mem_ring eq_mul_vec_of_real_pair analytic_chart_pullback recursive_weight_bound)
open analytic_on_complex_ball.P (valuation_subring_coordinate_criterion local_parameter_action_1 exists_bounded_polynomial_coefficients)
open U
open scoped N.monodromy_comparison_condition
open Metric
open analytic_on_complex_ball (wit_100)
open analytic_on_complex_ball.P (intertwining_condition matrix_action_mem_of_maps_le)
open holds_after_finite_extension (HomogeneousConePresentation)
open W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action)
variable {D : IsHypersurfacePresentation} {M k w : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ}

theorem computable_pred_exists_mem_list {δ : ℝ} (h : 0 < δ) (m : ℕ) : ∃ C, ∀ σ : ℝ, 0 ≤ σ → Real.exp (-(δ * σ)) * (1 + σ) ^ m ≤ C :=
  ⟨m.factorial * Real.exp δ / δ ^ m, fun σ z => by
    have := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (δ * (1 + σ)) (by positivity) m)
    rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_left_comm,
      ← Real.exp_add, mul_comm (1 + σ), show δ * σ + δ = δ * (1 + σ) by ring]
    exact this⟩
theorem exists_norm_bound_on_compact_domain (M0 : 0 < M) (h : D.OrthogonalTripotentDecomposition M k f) (u : SeparatingPolynomialData D k f) (a : D.CompactDomainData) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, eta_pos, O, h_loc_24446, o', -, H⟩ := matrix_lattice_of_coprime_level D M a a.K M0 a.exists_finite_valuation_cover_2.1 a.exists_finite_valuation_cover_2.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  obtain ⟨scale_eq_1, evr_100, blm_100⟩ := analytic_on_complex_ball.Y.exists_analytic_factor_prod (isOpen_ball.prod h_loc_24446) a1 (fun p m j e => a3 u p m ⟨j, e⟩) Finset.univ
  have δ0 : 0 < Real.pi / M := by positivity
  have exists_subst_hom_preserving_constant := Set.prod_mono (closedBall_subset_ball (x := (0 : Fin a.m → ℂ))
    (Real.one_lt_exp_iff.2 (show 0 < Real.pi * η / M by positivity))) o'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.exists_finite_valuation_cover_2.1.image_of_continuousOn (((exi_103 D).1 _ exists_bounded_polynomial_coefficients).1.mono a.exists_finite_valuation_cover_2.2))
    ).exists_bound_of_continuousOn (evr_100.continuousOn.mono exists_subst_hom_preserving_constant)
  obtain ⟨B, b, constantZero_1, hB⟩ := analytic_on_complex_ball.Y.norm_linear_combination_polynomial_bound a common_zero_iff_of_span_eq
  obtain ⟨E, hE⟩ := computable_pred_exists_mem_list δ0 (b * k)
  refine ⟨|C| * B ^ k * E, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have q : ∀ j, ‖SiegelGeometry.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi / M * t j)) := fun j => by rw [analytic_on_complex_ball.Y.norm_ex_div_two_mul M0, I_mul_im, ofReal_re]
  have m : ((fun j => SiegelGeometry.ex (I * t j / (2 * M))), D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (q j).trans_le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg δ0.le (t0 j))))), x, hx, rfl⟩
  have s0 : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun j _ => t0 j
  have n : ‖fun j => I * t j‖ ≤ ∑ j, t j := (pi_norm_le_iff_of_nonneg s0).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (t0 j)]
    exact Finset.single_le_sum (fun j _ => t0 j) (Finset.mem_univ j)
  have power_growth_estimate_of_le_pow := (hB _ x (a.exists_finite_valuation_cover_2.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right n 1) b) constantZero_1)
  rw [← a2 x (a.exists_finite_valuation_cover_2.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => by rw [I_mul_im, ofReal_re]; linarith [t0 j]) tr, blm_100 _ (exists_subst_hom_preserving_constant m), norm_mul,
    norm_mul, norm_pow, norm_prod]
  simp only [q]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ((hC _ m).trans (le_abs_self C)) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) power_growth_estimate_of_le_pow k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (hE _ s0) (by positivity)))
  rw [mul_pow, ← pow_mul]
  ring
theorem bdd_above_of_generating_data (commuting_span_involution_bound : analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition) (M0 : 0 < M) (d : 3 ∣ M) (h : D.OrthogonalTripotentDecomposition M k f) (u : SeparatingPolynomialData D k f) : has_normalized_inverse_data D k f := by
  obtain ⟨𝒞, f1, f2, -⟩ := commuting_span_involution_bound D M M0 d
  choose C hC using exists_norm_bound_on_compact_domain M0 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C' ^ 2, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← norm_sq_eq_step_sum, ← integrality_test_action_invariant h i m]
  exact pow_le_pow_left₀ form_weight_nonneg ((exists_uniform_weight_power_bound (matrix_action_mem_of_maps_le (admissible_of_mem_level i) m)).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))) 2
theorem derivative_chart_column (c : HomogeneousConePresentation D) (h : D.DifferentiablePointGerm f) (hy : y ∈ D.X) (v : Fin c.N → ℂ) :
    deriv_eval_eq_sum_linear_coeff_mul_deriv D (c.B *ᵥ v) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) v := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (differentiable_at_chart_point c h m).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • v) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← holds_after_finite_extension.AnalyticMap_3.lower_right_block c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
theorem period_eigenvector_estimate (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (commuting_span_involution_bound : analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition) (c : HomogeneousConePresentation D) (M0 : 0 < M) (d : 3 ∣ M) {N : ℕ} (e : N = c.N) {β : Fin N → complex_coordinate_condition D.n ℂ}
    (hβ : ∀ i, D.pm D.y₀ *ᵥ β i = β i) {s : Fin (N + 1) → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, D.OrthogonalTripotentDecomposition M k (s i))
    (hg : ∀ y, g y = (of fun j => (Fin.cons (s j y) fun i => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (s j) y : Fin (N + 1) → ℂ)).det) :
    D.OrthogonalTripotentDecomposition M (k * (N + 1) + 1) g ∧ has_normalized_inverse_data D (k * (N + 1) + 1) g := by
  subst e
  choose v wed_100 using fun i => holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c corrected_block_apply conjugate_commutation_criterion (β i)
  have F : D.OrthogonalTripotentDecomposition M ((c.N + 1) * k + 1) (complex_parameter_condition_1 c s) := holds_after_finite_extension.AnalyticContinuation_1.matrix_condition_of_graded_generators corrected_block_apply conjugate_commutation_criterion dyadic_quadratic_valuation_bound D c M k s h
  obtain ⟨C, b⟩ := bdd_above_of_generating_data commuting_span_involution_bound M0 d F (eventually_one_le_weighted_norm_sq c M0 h)
  have e : ∀ y ∈ D.X, g y = complex_parameter_condition_1 c s y * (of v)ᵀ.det := fun y m => by
    rw [hg, complex_parameter_condition_1, holds_after_finite_extension.AnalyticContinuation_1.wronskian_mul_common_factor (s := 1) (μ := 0) (x := fun i => s i y) (l := fun i => (fderiv ℂ (fun v => s i (c.pt v)) (c.cd y)).comp
      (LinearMap.toContinuousLinearMap (of v)ᵀ.mulVecLin)) (fun i => (one_mul _).symm) fun i u => by
        rw [one_mul, Pi.zero_apply, mul_zero, add_zero]; rfl, one_pow, one_mul]
    refine congrArg det (congrArg of (funext fun j => congrArg _ (funext fun i => ?_)))
    rw [← hβ, ← wed_100, derivative_chart_column c (h j).1.1 m]
    exact congrArg _ (mulVec_single_one (of v)ᵀ i).symm
  rw [mul_comm k]
  exact ⟨⟨analytic_on_complex_ball.P.mem_of_eq_on_domain (f := (of v)ᵀ.det • complex_parameter_condition_1 c s) ((intertwining_condition D).smul_mem F.1 _) fun y m => (e y m).trans (mul_comm _ _),
    fun γ i y m => by rw [e _ (matrix_action_mem_of_maps_le (admissible_of_mem_level i) m), e y m, F.2 γ i y m, mul_assoc]⟩, C * ‖(of v)ᵀ.det‖ ^ 2, fun y m => by
      rw [e y m, norm_mul, mul_pow, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (b y m) (sq_nonneg _)⟩
theorem nonproportional_of_distinct_unit_residues (nm : finite_fiber_closure) (a : D.CompactDomainData) (S : ℝ) : ∃ R, ∀ t : complex_coordinate_condition a.m ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ a.K, ∀ y, real_pair_transform_condition D (G a t I) x y →
    sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (G a t I) x‖ ^ 2 ≤ S → ‖y‖ ≤ R := by
  obtain ⟨c, c0, nm⟩ := nm D.n
  obtain ⟨C, e, b, -⟩ := (common_zero_iff_of_span_eq D).2.2.2.2
  obtain ⟨R, hR⟩ := a.exists_finite_valuation_cover_2.1.isBounded.exists_norm_le
  obtain ⟨μ, mu_ne_zero, hμ⟩ := N.ContinuousMatrix.exists_exponential_summability D a.K a.exists_finite_valuation_cover_2.2 a.exists_finite_valuation_cover_2.1
  refine ⟨R + √(|C| * (1 + R) ^ e * S * c / μ), fun t t0 x m y tr s => ?_⟩
  have hx := a.exists_finite_valuation_cover_2.2 m
  have r := hR x m
  have tendsto_inv_pow_at_top_zero := (norm_nonneg x).trans r
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := nm D le_rfl y tr.1 x hx
  have com_109 : 1 ≤ |C| * (1 + R) ^ e * sum_100 D x := (b x hx).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg C)) (inner_product_bound_pos_2 hx).le)
  have shifted_commutator_sandwich_eq_zero := mul_pow_submodule_mono hx (exists_real_pair_transform_1 hx t0) (t := 2 * I.im) zero_le_one (by simp)
  have mul_106 := lie_representation_comparison hx tr
  rw [ofReal_one, mul_one] at shifted_commutator_sandwich_eq_zero
  rw [curve_point_vanishing_of_fiber_hypotheses hx tr] at s
  have p0 := (norm_pos_iff.2 (residue_map_ne_zero hx tr)).trans_le shifted_commutator_sandwich_eq_zero
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : sum_100 D x ≤ S * lie_representation_of_adjoint_generation D y x := (le_of_mul_le_mul_right (mul_106.ge.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) shifted_commutator_sandwich_eq_zero 2) n1.le).trans_eq (by ring))) p0).trans (mul_le_mul_of_nonneg_right s n1.le)
  have d := hμ x m (y - x)
  have c1 : (0 : ℝ) < c := by positivity
  have d0 : 0 ≤ deriv_div_sub_of_eigenvectors D x y / c := div_nonneg (le_trans (by positivity) d) c1.le
  have adjoint_relation_of_local_coordinates : 0 ≤ |C| * (1 + R) ^ e := by positivity
  generalize |C| * (1 + R) ^ e = T at com_109 adjoint_relation_of_local_coordinates
  have scaled_product_le_scaled_sq : deriv_div_sub_of_eigenvectors D x y / c ≤ T * S := by
    linarith [mul_le_mul_of_nonneg_right (com_109.trans (mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection adjoint_relation_of_local_coordinates)) (add_nonneg zero_le_one d0),
      mul_le_mul_of_nonneg_left power_growth_estimate_of_le_pow (mul_nonneg adjoint_relation_of_local_coordinates (p0.le.trans s))]
  linarith [Real.le_sqrt_of_sq_le ((le_div_iff₀' mu_ne_zero).2 (d.trans ((div_le_iff₀ c1).1 scaled_product_le_scaled_sq))), norm_sub_norm_le y x]
theorem norm_bounded_on_sublevel (nm : finite_fiber_closure) {a : D.CompactDomainData} (p : w * k ≠ 0) (l : wit_100 a k f) {C' : ℝ} (h : ∀ y ∈ D.X, ‖f y ^ w‖ ≤ C' * ‖g y‖ ^ k) (C : ℝ) :
    ∃ R, ∀ y ∈ a.set, isi_100 D w g y < C → ‖y‖ ≤ R := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨R, r⟩ := nonproportional_of_distinct_unit_residues nm a (1 + (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2)
  refine ⟨R, fun y ⟨t, t0, x, m, tr⟩ s => r t t0 x m y tr ?_⟩
  have shifted_commutator_sandwich_eq_zero := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
    (l x m _ y (fun j => by simpa using t0 j) tr) w).trans ((norm_pow _ _).ge.trans (h y tr.1))) 2
  have mul_106 := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ form_weight_nonneg s.le 2) k
  have symmetric_shear_conjugation := (inner_product_bound_pos_2 tr.1).le
  rw [norm_sq_eq_step_sum] at mul_106
  change sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => I * t j)) x‖ ^ 2 ≤ _
  generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => I * t j)) x‖ = J at shifted_commutator_sandwich_eq_zero
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (sum_100 D y * J ^ 2) ^ (w * k) ≤ (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2 := (le_div_iff₀ (by positivity)).2
    (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (pow_nonneg symmetric_shear_conjugation (w * k))).trans
      (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left mul_106 (sq_nonneg C')).trans_eq (by ring)))))
  exact (le_total _ 1).elim (fun q => q.trans (le_add_of_nonneg_right (by positivity))) fun q =>
    ((le_self_pow₀ q p).trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans (le_add_of_nonneg_left zero_le_one)

theorem homogeneous_dehomogenization_bound (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (commuting_span_involution_bound : analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition) (nm : finite_fiber_closure) : minor_vanishing_differential_condition := fun D M w r z β J M0 d hz hβ => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  refine and_assoc.1 ⟨period_eigenvector_estimate dyadic_quadratic_valuation_bound commuting_span_involution_bound c M0 d (polynomial_differential_condition_15.ContinuousMatrix_1.dimension_eq_cone_rank corrected_block_apply conjugate_commutation_criterion c) hβ.2 (fun j => hz (J j)) fun _ => rfl, fun C wei_121 h => ?_⟩
  obtain ⟨𝒞, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := commuting_span_involution_bound D M M0 d
  have n : ∀ y, ‖(‖z y‖ : ℂ)‖ = ‖z y‖ := fun y => by rw [norm_real, norm_norm]
  have : ∀ a ∈ 𝒞, ∃ R, ∀ y ∈ a.set, isi_100 D w (fun y => ‖z y‖) y < C → ‖y‖ ≤ R := fun a m => by
    obtain ⟨k, f, com_109, hf, l⟩ := map_ring_bifiltration_exp_mul_exp a m
    obtain ⟨C', b⟩ := h k (f ^ w) ⟨(intertwining_condition D).pow_mem hf.1 w, fun γ i y m => by
      rw [Pi.pow_apply, Pi.pow_apply, hf.2 γ i y m, mul_pow, ← pow_mul, mul_comm k]⟩
    exact norm_bounded_on_sublevel nm (mul_pos wei_121 com_109).ne' l (C' := C') (fun y m => by rw [n]; exact b y m) C
  choose! R hR using this
  obtain ⟨R', hR'⟩ := (f1.image R).bddAbove
  refine ⟨D.X ∩ closedBall 0 R', Set.inter_subset_left, (isCompact_closedBall _ _).inter_left (corrected_block_apply _ D.L _ D.mem).2.2.2.1,
    fun y m => not_lt.1 fun s => m.2 ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m.1
  refine ⟨γ⁻¹, inv_mem i, arithmeticAction_1 γ y, ⟨matrix_action_mem_of_maps_le (admissible_of_mem_level i) m.1, mem_closedBall_zero_iff.2 ((hR a ha _ q ?_).trans (hR' ⟨a, ha, rfl⟩))⟩, by
    rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action]⟩
  rwa [weighted_value_action_invariant (admissible_of_mem_level i) m.1 (by
    rw [n, n, show z (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w • z y from funext fun l => (hz l).2 γ i y m.1, norm_smul, norm_pow]), isi_100, n]

end finite_scale_index.polynomial_differentiation_condition_1.H
