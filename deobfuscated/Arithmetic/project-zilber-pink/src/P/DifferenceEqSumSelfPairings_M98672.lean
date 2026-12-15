import P.CurvePointVanishingOfFiberHypotheses_M66035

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
open analytic_on_complex_ball.P (exists_computable_bound coefficient_bound_of_algebraic_independence E annihilator_estimate_of_mem negated_matrix_parameter_bound block_coordinates_eq_real projections_of_pos_eigenvector)
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

theorem single_one_nonneg {m : ℕ} (j i : Fin m) : 0 ≤ (Pi.single j 1 : complex_coordinate_condition m ℝ) i := by by_cases e : i = j <;> simp [e]
def tangent_size (y : complex_coordinate_condition D.n ℝ) (v : complex_coordinate_condition D.n ℂ) : ℝ := 𝐐[D, y] (re ∘ v) (re ∘ v) + 𝐐[D, y] (im ∘ v) (im ∘ v)
variable (hy : y ∈ D.X)
include hy
theorem tangent_size_complex_matrix_le {A B : transform_compatible D.n ℝ} {r : ℝ} (a : ∀ u, 𝐐[D, y] (A *ᵥ u) (A *ᵥ u) ≤ r * 𝐐[D, y] u u)
    (b : ∀ u, 𝐐[D, y] (B *ᵥ u) (B *ᵥ u) ≤ r * 𝐐[D, y] u u) (v : complex_coordinate_condition D.n ℂ) :
    tangent_size y ((A.map ofReal + I • B.map ofReal) *ᵥ v) ≤ 4 * r * tangent_size y v := by
  have e1 : re ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (re ∘ v) - B *ᵥ (im ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  have e2 : im ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (im ∘ v) + B *ᵥ (re ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rw [tangent_size, e1, e2, tangent_size]
  linarith [(matrix_reduction_of_auxiliary_bounds hy).quadratic_sub_le (A *ᵥ (re ∘ v)) (B *ᵥ (im ∘ v)), (matrix_reduction_of_auxiliary_bounds hy).quadratic_add_rat_smul (A *ᵥ (im ∘ v)) (B *ᵥ (re ∘ v)), a (re ∘ v), a (im ∘ v),
    b (re ∘ v), b (im ∘ v)]
theorem tangent_size_quadratic_bound (Z : complex_coordinate_condition D.n ℝ) {r σ : ℝ} (s : σ ^ 2 = 1) (a : 𝐐[D, y] Z Z ≤ r) (b : 𝐐[D, y] Z Z ^ 2 ≤ r) (v : complex_coordinate_condition D.n ℂ) :
    tangent_size y (((σ : ℂ) • D.complex_structure_intertwine Z ^ 2 + I • D.complex_structure_intertwine Z) *ᵥ v) ≤ 4 * r * tangent_size y v := by
  have := tangent_size_complex_matrix_le hy (A := σ • (ad D.L ℝ Z * ad D.L ℝ Z)) (B := ad D.L ℝ Z) (r := r) (fun u => by
    rw [smul_mulVec, N.A.approximate_quadratic_form_smul_diag, s, one_mul, ← mulVec_mulVec]
    exact ((matrix_reduction_of_auxiliary_bounds hy).power_series_lift_of_generators Z _).trans ((mul_le_mul_of_nonneg_left ((matrix_reduction_of_auxiliary_bounds hy).power_series_lift_of_generators Z u) ((matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem Z)).trans (by
      rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right b ((matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem u))))
    (fun u => ((matrix_reduction_of_auxiliary_bounds hy).power_series_lift_of_generators Z u).trans (mul_le_mul_of_nonneg_right a ((matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem u))) v
  rwa [show (σ • (ad D.L ℝ Z * ad D.L ℝ Z)).map ofReal = (σ : ℂ) • D.complex_structure_intertwine Z ^ 2 by
    rw [sq, N.AnalyticDerivatives.ad_of_real, ← local_number_field_estimate]; ext; simp, ← N.AnalyticDerivatives.ad_of_real] at this
theorem det_transformed_matrix_ne_zero {Z : complex_coordinate_condition D.n ℝ} {ν : ℝ} (n : D.n + 1 ≤ ν) (h : 16 * ν ^ 2 * 𝐐[D, y] Z Z < 1) :
    (exists_computable_bound (D.exi_101 y) (D.e2 ((2 * I) • block_mem_lie_algebra_iff Z))).det ≠ 0 := fun d => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ u, D.exi_101 y *ᵥ D.exi_101 y *ᵥ u = D.exi_101 y *ᵥ u := fun u => by rw [mulVec_mulVec, analytic_on_complex_ball.P.projection_projection_eq_inter hy]
  rw [exists_computable_bound, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have e1 := congrArg (D.exi_101 y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pp, sub_self, add_zero, mulVec_zero] at e1
  rw [e1, zero_add, sub_eq_zero] at e
  rw [← e, show D.e2 ((2 * I) • block_mem_lie_algebra_iff Z) = 1 + (2 : ℂ) • (((-1 : ℝ) : ℂ) • D.complex_structure_intertwine Z ^ 2 + I • D.complex_structure_intertwine Z) by
    rw [IsHypersurfacePresentation.e2, L.ad_smul_of_comm_ring, smul_pow, mul_pow, I_sq, ← IsHypersurfacePresentation.complex_structure_intertwine]; push_cast; module, add_mulVec, one_mulVec, mulVec_add, ← e,
    smul_mulVec, mulVec_smul] at e1
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have z := (matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem Z
  have q := quadratic_value_le_dimension (L.mem_homogeneous_system_1 hy)
  have map_zeta_ratio_inv_action : 𝐐[D, y] Z Z ≤ 1 := by nlinarith [mul_nonneg z (show 0 ≤ ν ^ 2 - 1 by nlinarith)]
  have shifted_commutator_sandwich_eq_zero := tangent_size_quadratic_bound hy Z (σ := -1) (by norm_num) le_rfl (by nlinarith) v
  generalize (((-1 : ℝ) : ℂ) • D.complex_structure_intertwine Z ^ 2 + I • D.complex_structure_intertwine Z) *ᵥ v = u at e1 shifted_commutator_sandwich_eq_zero
  have mul_106 := tangent_size_quadratic_bound hy y (σ := 1) (r := ν ^ 2) (by norm_num) (by nlinarith)
    (pow_le_pow_left₀ ((matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem y) (by linarith) 2) u
  rw [show (((1 : ℝ) : ℂ) • D.complex_structure_intertwine y ^ 2 + I • D.complex_structure_intertwine y) *ᵥ u = v by
    rw [show ((1 : ℝ) : ℂ) • D.complex_structure_intertwine y ^ 2 + I • D.complex_structure_intertwine y = (-2 : ℂ) • D.exi_101 y by rw [IsHypersurfacePresentation.exi_101]; push_cast; module, smul_mulVec]
    linear_combination (norm := module) (-1 : ℂ) • e1] at mul_106
  have a := (matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem (re ∘ v)
  have b := (matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem (im ∘ v)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : tangent_size y v ≤ 0 := by
    have := mul_106.trans (mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (by positivity))
    nlinarith [add_nonneg a b, show tangent_size y v = _ from rfl]
  rw [tangent_size] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  exact v0 (funext fun i => Complex.ext (congrFun ((matrix_reduction_of_auxiliary_bounds hy).scalar_eq_zero_of_zero_map (by linarith : 𝐐[D, y] (re ∘ v) (re ∘ v) = 0)) i)
    (congrFun ((matrix_reduction_of_auxiliary_bounds hy).scalar_eq_zero_of_zero_map (by linarith : 𝐐[D, y] (im ∘ v) (im ∘ v) = 0)) i))
variable {a : D.CompactDomainData} {c : complex_coordinate_condition a.m ℝ}
theorem norm_det_transform_bound (ζ : ℂ) : ‖compatible_residue_maps a c y ζ‖ = sum_100 D y * ‖(exists_computable_bound (D.exi_101 y) (G a c ζ)).det‖ := by
  rw [compatible_residue_maps, analytic_on_complex_ball.P.automorphy_factor_eq_det, analytic_on_complex_ball.P.exists_nonzero_eval_factor, ← norm_mul, ← (annihilator_estimate_of_mem exi_103 weighted_projectors_mul_inverse hy).det (annihilator_estimate_of_mem exi_103 weighted_projectors_mul_inverse hy).coefficient_bound_of_algebraic_independence, analytic_on_complex_ball.P.involution_second_embedding, exists_bounded_integer_kernel_generators]
theorem exists_real_pair_transform {S : Set ℂ} (p : IsPreconnected S) (z : 0 ∈ S) (h : ∀ ζ ∈ S, compatible_residue_maps a c y (I * (2 * ζ.im : ℝ)) ≠ 0) :
    ∀ ζ ∈ S, ∃ x, real_pair_transform_condition D (G a c ζ) y x := by
  obtain ⟨C, _, b, -⟩ := (common_zero_iff_of_span_eq D).2.2.2.2
  have cG : Continuous (G a c) := negated_matrix_parameter_bound.comp (f := fun ζ : ℂ => a.complex_linear_combination_1 (ζ • block_mem_lie_algebra_iff c)) (by simp only [linear_combination_smul]; fun_prop)
  have exists_alg_equiv_of_fixed_values : ∀ g, Continuous fun q => D.automorphy_factor_pow_ne_zero_and_continuous (g * G a c q) y := fun g => continuous_iff_continuousAt.2 fun q => (analytic_at_automorphy_factor a c g y q).continuousAt
  have w : Continuous fun q : ℂ × complex_coordinate_condition D.n ℝ => block_mem_lie_algebra_iff q.2 - G a c q.1 *ᵥ block_mem_lie_algebra_iff y :=
    (block_coordinates_eq_real.comp continuous_snd).sub ((cG.comp continuous_fst).matrix_mulVec continuous_const)
  have cl : IsClosed {q : ℂ × complex_coordinate_condition D.n ℝ | real_pair_transform_condition D (G a c q.1) y q.2} := ((L.lie_norm_bound _ D.L _ D.mem).2.2.2.1.preimage
    continuous_snd).inter (isClosed_eq ((projections_of_pos_eigenvector.comp continuous_snd).matrix_mulVec w) w)
  refine p.subset_of_closure_inter_subset (u := {ζ | ∃ x, real_pair_transform_condition D (G a c ζ) y x}) (isOpen_iff_mem_nhds.2 fun ζ ⟨x, t⟩ =>
    (eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap hy (analytic_at_parametric_map a c ζ) (product_automorphism_of_fixed_vectors a c) t).1.mono fun q h => ⟨_, h⟩) ⟨0, z, y, (g_zero_eq_one a c).symm ▸ N.AnalyticDerivatives.real_pair_one hy⟩
    fun ζ ⟨m, s⟩ => ?_
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := mem_closure_iff_seq_limit.1 m
  choose x t using u1
  have l1 : Tendsto (fun i => ‖compatible_residue_maps a c y (I * (2 * (u i).im : ℝ))‖) atTop (𝓝 ‖compatible_residue_maps a c y (I * (2 * ζ.im : ℝ))‖) :=
    ((((exists_alg_equiv_of_fixed_values (exists_bounded_integer_kernel_generators D y)).comp (f := fun q : ℂ => I * (2 * q.im : ℝ)) (by fun_prop)).tendsto ζ).comp mem_subfield_of_algebraic_sequence).norm
  have p0 := norm_pos_iff.2 (h ζ s)
  have exists_square_decomposition_of_quartic := ((((((exists_alg_equiv_of_fixed_values 1).tendsto ζ).comp mem_subfield_of_algebraic_sequence).norm.pow 2).const_mul C).div l1 p0.ne').eventually_le_const (lt_add_one _)
  obtain ⟨x', -, φ, h_loc_3617, h_mem_2215⟩ := tendsto_subseq_of_frequently_bounded (x := x) (Metric.isBounded_closedBall (x := 0))
    ((exists_square_decomposition_of_quartic.and (l1.eventually_const_lt p0)).mono fun i k => mem_closedBall_zero_iff.2 (le_trans ((le_div_iff₀ k.2).2 (by
      rw [← curve_point_vanishing_of_fiber_hypotheses hy (t i), ← mul_assoc]
      simp only [Function.comp, one_mul]
      exact mul_le_mul_of_nonneg_right (b _ (t i).1).2.2.1 (sq_nonneg _))) k.1)).frequently
  exact ⟨x', cl.mem_of_tendsto ((mem_subfield_of_algebraic_sequence.comp h_loc_3617.tendsto_atTop).prodMk_nhds h_mem_2215) (.of_forall fun i => t (φ i))⟩
theorem exists_real_pair_transform_1 (c0 : ∀ j, 0 ≤ c j) (ζ : ℂ) (h : 0 ≤ ζ.im) : ∃ x, real_pair_transform_condition D (G a c ζ) y x :=
  a.pos (ζ • block_mem_lie_algebra_iff c) (fun j => by simpa [block_mem_lie_algebra_iff] using mul_nonneg h (c0 j)) y hy
omit hy

theorem difference_eq_sum_self_pairings : power_series_local_valuation_condition := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [quadratic_form_eq_neg_dot_product] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have h_loc_2383 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := exists_real_pair_transform hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (exists_real_pair_transform_1 hy (single_one_nonneg j) _ (by simpa using k)).elim fun _ t => residue_map_ne_zero hy t) fun k => by
        rw [← norm_ne_zero_iff, norm_det_transform_bound hy, G, linear_combination_smul, linear_combination_single, show (I * (2 * ζ.im : ℝ)) • block_mem_lie_algebra_iff (projective_line_zero_count (a.N j)) =
          (2 * I) • block_mem_lie_algebra_iff (ζ.im • projective_line_zero_count (a.N j)) from funext fun i => by simp only [block_mem_lie_algebra_iff, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (inner_product_bound_pos_2 hy).ne' (norm_ne_zero_iff.2 (det_transformed_matrix_ne_zero hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem (projective_line_zero_count (a.N j))))
        rw [N.A.approximate_quadratic_form_smul_diag]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => chosen_value_spec (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => transform_point y (G a (Pi.single j 1) z), fun t => ‖compatible_residue_maps a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / sum_100 D y,
    (rare_error_matrix_condition hy j).atTop_div_const (inner_product_bound_pos_2 hy), ?_, fun f hf z m => (analytic_at_transformed_germ hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(single_coordinate_evaluation a j z).subst (motive := fun g => real_pair_transform_condition D g y _) (T' z m), by
      rw [← single_coordinate_evaluation, curve_point_vanishing_of_fiber_hypotheses hy (T' z m), div_mul_cancel₀ _ (inner_product_bound_pos_2 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have h_le_8259 : δ ≤ 1 := by nlinarith
  have k := residue_norm_comparison hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have shifted_commutator_sandwich_eq_zero := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have mul_106 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at shifted_commutator_sandwich_eq_zero
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_residue_map_zero] at k
  refine (le_div_iff₀ (inner_product_bound_pos_2 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (inner_product_bound_pos_2 hy).le) k)
  push_cast
  nlinarith⟩
theorem analytic_differential_condition_holds : analytic_extension_property_4 := fun _ _ _ => difference_eq_sum_self_pairings

end finite_scale_index.polynomial_differentiation_condition_1.H
