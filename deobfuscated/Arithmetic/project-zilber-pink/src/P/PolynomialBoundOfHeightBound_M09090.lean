import P.IntegralFieldRealization_M64320
import P.IntegerMatrixDecayBound_M40111
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsGluedResidueData_M19028

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AbelianUniformizationData_1
open Matrix Filter Topology Metric differential_continuity_condition.ClosedProjectiveEmbedding
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (matrix_action_mem_of_maps_le one_matrix_action matrix_mul_action_eq_comp_apply local_parameter_mul valuation_subring_coordinate_criterion one_le_log_norm_discr_sum)

theorem _root_.PolynomialMethods.PolynomialSpan_4.AnalyticMaps_1.growth_estimate_on_homogeneous_cone (cn : smooth_continuity_condition_2) {D : IsHypersurfacePresentation} (c : holds_after_finite_extension.HomogeneousConePresentation D) {M a k : ℕ} {Γ : Subgroup (matrix_transformation_group D.n)} (le : Γ ≤ D.norm_kronecker_eq_mul M)
    {h : complex_coordinate_condition D.n ℝ → ℂ} {C : ℝ} (hh : D.DifferentiablePointGerm h) (b : ∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) (dot_product_ad_eq : 2 * (a + 2 * (D.n * D.n + 2)) ≤ k) :
    RationalBoxApproximation.exists_etale_chart_auxiliary D Γ k h ∈ D.affine_pullback_mem ∧ RationalBoxApproximation.AdicLiftingConditions D Γ k (RationalBoxApproximation.exists_etale_chart_auxiliary D Γ k h) := by
  have cont_diff_at_smul_fderiv_apply : Summable fun A : transform_compatible D.n ℤ => (1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)|)⁻¹ ^ (D.n * D.n + 2) := by
    haveI : PolynomialMethods.FiniteVariableFamily.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
    have o : ∀ A : transform_compatible D.n ℤ, 1 ≤ 1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)| := fun A => le_add_of_nonneg_right (by positivity)
    have h := summable_inv_pow_of_coordinates (fun (A : transform_compatible D.n ℤ) (p : Fin D.n × Fin D.n) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
      congrFun e (i, j)) _ 1 1 o fun A p => by
        linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
    rwa [one_mul, Fintype.card_prod, Fintype.card_fin] at h
  generalize D.n * D.n + 2 = m at cont_diff_at_smul_fderiv_apply dot_product_ad_eq
  have la : ∀ γ : Γ, real_matrix_condition D.L D.y₀ γ.1 := fun γ => holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (le γ.2)
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := analytic_on_complex_ball.P.exists_arithmetic_entry_bound (D := D) L.lie_norm_bound
  obtain ⟨u, hu, h1⟩ : ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖arithmeticAction_1 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, (cont_diff_at_smul_fderiv_apply.comp_injective (i := fun γ : Γ => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_log_norm_discr_sum _) (one_le_log_norm_discr_sum _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (la γ) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(analytic_on_complex_ball.sum_100 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : FiniteScaleParameters D.X (fun γ : Γ => arithmeticAction_1 γ.1) (fun γ => D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1)) (fun y => √(analytic_on_complex_ball.sum_100 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => matrix_action_mem_of_maps_le (la γ) u, fun y _ => one_matrix_action y, fun γ δ y u => ⟨matrix_mul_action_eq_comp_apply _ _ y,
      (congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · y) (local_parameter_mul γ.1 δ.1)).trans ((valuation_subring_coordinate_criterion cn (la δ) u).2.1 _)⟩, fun γ y u => by
        rw [← (valuation_subring_coordinate_criterion cn (la γ) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, one_le_log_norm_discr_sum y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, inverse_matrix_relations, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(analytic_on_complex_ball.sum_100 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) dot_product_ad_eq)
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(analytic_on_complex_ball.sum_100 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : Γ, D.DifferentiablePointGerm (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ.1 k h) := fun γ => analytic_on_complex_ball.P.differentiable_germ_div_pow (analytic_on_complex_ball.P.arithmetic_pullback_mem c (la γ) ⟨hh, C, a, b⟩).1
    (analytic_on_complex_ball.P.automorphy_factor_mem cn _).1 (fun y hy => (valuation_subring_coordinate_criterion cn (la γ) hy).1) k
  have norm_sq_mul_pow_le_sum_of_squares : ∀ γ : Γ, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)), fun y hy => by
      obtain ⟨symmetric_shear_conjugation, g1, -, g2, -⟩ := g y hy
      have shifted_commutator_sandwich_eq_zero := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (one_le_log_norm_discr_sum _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (one_le_log_norm_discr_sum y)) m)))) inverse_matrix_relations))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one symmetric_shear_conjugation.le g1 two_ne_zero)) symmetric_shear_conjugation.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  exact ⟨(analytic_on_complex_ball.P.tsum_mem_affine_pullback c ho (hu.mul_left _) norm_sq_mul_pow_le_sum_of_squares).1, fun γ i y hy => K.exists_computable_theta_level k ⟨γ, i⟩ hy⟩
end finite_scale_index.polynomial_differentiation_condition_1.AbelianUniformizationData_1

namespace finite_scale_index.polynomial_differentiation_condition_1.J
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 finite_family_type)
open analytic_on_complex_ball.P (intertwining_condition matrix_action_mem_of_maps_le one_matrix_action matrix_mul_action_eq_comp_apply one_le_log_norm_discr_sum automorphy_factor_one)

theorem _root_.PolynomialMethods.PolynomialSpan_4.AnalyticMaps_1.polynomial_bound_of_height_bound (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (fr : Lie.dehomogenization_coeff_spec_1) (lv : F.CanonicalHeights_1) (cn : smooth_continuity_condition_2)
    (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (matrix_lattice_of_coprime_level : finite_family_type) (commuting_span_involution_bound : analytic_on_complex_ball.complex_intermediate_field_bound.filter_topology_condition) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (wz : fib_100.analytic_mv_polynomial_condition) (he : coordinate_decomposition_on_convex_domain) (bounded_aeval_int : absolute_value_hypothesis) (dg : graded_generator_separating_origin) :
    PolynomialMethods.PolynomialSpan_4.exists_section_separating_translates := by
  intro D M k r s 𝒯 p d _ wt Γ le b w hb hn hr hk hw y hy
  have fs := weight_submonoid.P.coordinate_decomposition wt
  have h : ∀ j f, D.OrthogonalTripotentDecomposition M (k * j) f → W.Int D.X Set.univ j f s := fun j f q => by
    obtain ⟨P, p1, p2⟩ := (wt.2 j f).1 q
    refine ⟨Polynomial.X - Polynomial.C P, Polynomial.monic_X_sub_C P, fun m => ⟨?_, fun _ => trivial⟩, fun x hx => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, p2 x hx, sub_self]⟩
    rw [Polynomial.natDegree_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simpa using p1.neg
    · simpa using MvPolynomial.isHomogeneous_one (Fin r) ℂ
    · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℂ 0
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (section_ne_zero_of_interpolation bounded_aeval_int p d h hy)
  obtain ⟨μ, hμ⟩ := tuple_scale_growth c hc ce local_congruence_of_intertwining bounded_aeval_int wz he p d wt.1 (fun i => (fs i).1.1) h hy n0
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := open_convex_bounded_neighborhood c hy
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := dg _ _ ((4 * D.n + 1) * k) _ μ _ def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 (Nat.mul_pos (Nat.succ_pos _) wt.1) (fun i => by
    have f : D.OrthogonalTripotentDecomposition M k fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(intertwining_condition D).sub_mem ((intertwining_condition D).smul_mem (fs i).1 _)
      ((intertwining_condition D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := scaled_span_pow_mul_mem ch weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level commuting_span_involution_bound auxiliary_polynomial_substitution_1 p d f
    exact polynomial_lift_preserves_relations c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (one_le_log_norm_discr_sum x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := exists_polynomial_growth_bound c hy (holds_after_finite_extension.AnalyticMap_3.inv_product_pos_and_le_inv_mul_pow c hc ce fr) g1
  obtain ⟨f1, f2⟩ := PolynomialMethods.PolynomialSpan_4.AnalyticMaps_1.growth_estimate_on_homogeneous_cone cn c le (differentiable_polynomial_family c g1.1) hC (k := w)
    (le_trans (by gcongr) ((PolynomialMethods.K.bound_of_contains_special_linear hb (2 * (b * ((4 * b + 1) * b) + 2 * (b * b + 2)))).trans hw))
  have map_zeta_ratio_inv_action : ∀ γ ∈ D.norm_kronecker_eq_mul M, γ ≠ 1 → admissible_polynomial_family_estimate y c G (arithmeticAction_1 γ y) = 0 := fun γ i q => by
    have m' := matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) hy
    refine lift_compatibility_of_intertwining _ (exists_local_polynomial_expansion c (f := 0) m').1 (fun z => q (congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image lv d hy ⟨γ, i⟩ ?_))) fun j => ?_
    · show arithmeticAction_1 γ y = y
      rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(exists_local_polynomial_expansion c m').2, show s (arithmeticAction_1 γ y) j = _ from (fs j).2 γ i y hy, show s (arithmeticAction_1 γ y) i₀ = _ from (fs i₀).2 γ i y hy]
      ring
  refine ⟨_, f1, f2, ?_, fun β i q => (tsum_congr fun γ => ?_).trans tsum_zero⟩
  · have e : RationalBoxApproximation.exists_etale_chart_auxiliary D Γ w (admissible_polynomial_family_estimate y c G) y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D 1 w (admissible_polynomial_family_estimate y c G) y := tsum_eq_single (1 : Γ) fun γ q => by
      exact div_eq_zero_iff.2 (.inl (map_zeta_ratio_inv_action γ (le γ.2) fun e => q (Subtype.ext e)))
    rw [e, analytic_on_complex_ball.height_estimate_of_quartic_duplication, one_matrix_action, show local_parameter D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, automorphy_factor_one cn hy, one_pow, div_one, admissible_polynomial_family_estimate, sub_self]
    exact g2
  · rw [← matrix_mul_action_eq_comp_apply, map_zeta_ratio_inv_action _ (mul_mem (le γ.2) i) fun e => q (by rw [eq_inv_of_mul_eq_one_right e]; exact inv_mem γ.2), zero_div]
end finite_scale_index.polynomial_differentiation_condition_1.J
