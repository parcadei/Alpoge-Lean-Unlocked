import P.MatrixBoundsOfEntrywiseApprox_M96109

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
open Matrix Complex Filter Topology NormedSpace
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at matrix_condition_mul_1 product_automorphism_inv)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients exists_chart_for_parameter_fiber E automorphy_factor_cocycle)
open finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5 (matrix_regular_at)
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {ξ η Z Z' : complex_coordinate_condition D.n ℂ} {G : transform_compatible D.n ℂ}

def mul_mem_both (A B : transform_compatible D.n ℂ) : N.Mie_100 D.n →L[ℂ] N.Mie_100 D.n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => of.symm (A * of M * B)
      map_add' := fun M N => (congrArg (· * B) (mul_add A (of M) (of N))).trans (add_mul _ _ _)
      map_smul' := fun c M => (congrArg (· * B) (Matrix.mul_smul A c (of M))).trans (Matrix.smul_mul _ _ _) }
theorem two_sided_mul_apply (A B M : transform_compatible D.n ℂ) : mul_mem_both A B M = (A * M * B : transform_compatible D.n ℂ) := rfl
section
open scoped Matrix.Norms.Operator
theorem has_deriv_at_matrix_transform (A : transform_compatible D.n ℂ) : HasDerivAt (F := N.Mie_100 D.n) (fun t : ℂ => (exp (t • A) : transform_compatible D.n ℂ)) A 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : ℂ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
end
open scoped Matrix.Norms.Elementwise
theorem has_100 (Z : complex_coordinate_condition D.n ℂ) : ∃ γ : ℂ → transform_compatible D.n ℂ, γ 0 = 1 ∧ (∀ t, ProductFieldAutomorphism D (γ t)) ∧
    HasDerivAt (F := N.Mie_100 D.n) γ (ad D.L ℂ Z) 0 :=
  ⟨fun t => exp (t • ad D.L ℂ Z), by simp only [zero_smul, NormedSpace.exp_zero], fun t => by
    simp only [← L.ad_smul_of_comm_ring]
    exact ⟨isUnit_det_of_right_inverse (L.exp_mul_exp_neg _), L.map_exp_ad_eq_conj _⟩, has_deriv_at_matrix_transform _⟩
theorem eq_zero_of_recursive_divisibility : D.co x x = 0 := by
  rw [IsHypersurfacePresentation.co, show D.pm x *ᵥ block_mem_lie_algebra_iff x = 0 from N.AnalyticDerivatives.transformed_matrix_kills_kernel (N.AnalyticDerivatives.ad_mul_vec_self_1 _), mulVec_zero, smul_zero]
theorem e_two_zero : D.e2 0 = 1 := by rw [IsHypersurfacePresentation.e2, L.ad_zero_2]; simp
theorem automorphy_factor_at_base (G : transform_compatible D.n ℂ) (x : complex_coordinate_condition D.n ℝ) : D.automorphy_factor_pow_ne_zero_and_continuous G x = D.automorphy_factor_pow_ne_zero_and_continuous (G * E D x) D.y₀ := by
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, eq_zero_of_recursive_divisibility, e_two_zero, mul_one, mul_assoc _ G]
theorem analytic_at_automorphy_factor_1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F → transform_compatible D.n ℂ} {p : F} (h : theta_conjugation_relation (analytic_at_subalgebra p) A)
    (x : complex_coordinate_condition D.n ℝ) : AnalyticAt ℂ (fun q => D.automorphy_factor_pow_ne_zero_and_continuous (A q) x) p :=
  matrix_regular_at.det (𝕜 := ℂ) (((((theta_conjugation_relation.const _).mul h).mul (theta_conjugation_relation.const _)).mul (theta_conjugation_relation.const _)).add (theta_conjugation_relation.const _))

variable (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
include ch weighted_projectors_mul_inverse
theorem has_deriv_at_identity_curve {γ : ℂ → transform_compatible D.n ℂ} (h0 : γ 0 = 1) (h : HasDerivAt (F := N.Mie_100 D.n) γ (ad D.L ℂ Z) 0) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.automorphy_factor_pow_ne_zero_and_continuous (γ t) x) (la D Z (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := has_deriv_at_det_one (n := D.n)
  have := a.comp_hasDerivAt_of_eq 0 (((mul_mem_both (D.exi_101 D.y₀) (E D x * D.exi_101 D.y₀)).hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (1 - D.exi_101 D.y₀ : transform_compatible D.n ℂ)) (Eq.trans (by rw [h0, mul_one, ← mul_assoc, (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).2.2, analytic_on_complex_ball.P.projection_projection_eq_inter exists_bounded_polynomial_coefficients, add_sub_cancel])
      (congrArg (fun M : transform_compatible D.n ℂ => M + (1 - D.exi_101 D.y₀)) (two_sided_mul_apply _ _ (γ 0)).symm))
  exact (this.congr_deriv ((congrArg A (two_sided_mul_apply _ _ _)).trans (b _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun M : transform_compatible D.n ℂ => det (M + (1 - D.exi_101 D.y₀)))
      ((mul_assoc _ _ _).trans (two_sided_mul_apply _ _ _).symm))
theorem separable_extension_valuation_aux (hx : x ∈ D.X) (a : ProductFieldAutomorphism D G) : real_pair_transform_condition D G x y ↔ real_pair_transform_condition D (G * E D x) D.y₀ y :=
  (((weighted_projectors_mul_inverse D).2.2 _ exists_bounded_polynomial_coefficients).2.2.2 _ _ (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).1 (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).2.1).2.1 _ _ a

variable (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion)
include permuted_coordinate_valuation_gap
theorem theta_bound_of_reduced_periods (a : ProductFieldAutomorphism D G) (t : real_pair_transform_condition D G D.y₀ y) : ∃ Ψ : N.Mie_100 D.n → complex_coordinate_condition D.n ℂ, AnalyticAt ℂ Ψ G ∧
    (∀ Z, fderiv ℂ Ψ G (ad D.L ℂ Z * G : transform_compatible D.n ℂ) = V D Z (D.co D.y₀ y)) ∧
    ∀ O ∈ 𝓝[D.X] y, ∀ᶠ M in 𝓝 G, ProductFieldAutomorphism D M → ∃ y' ∈ O, real_pair_transform_condition D M D.y₀ y' ∧ D.co D.y₀ y' = Ψ M := by
  obtain ⟨Φ, analytic_at_of_det_ne_zero, b, h⟩ := permuted_coordinate_valuation_gap D _ exists_bounded_polynomial_coefficients _ exists_bounded_polynomial_coefficients
  obtain ⟨_, -, -, h'⟩ := permuted_coordinate_valuation_gap D _ exists_bounded_polynomial_coefficients _ t.1
  have hy := t.1
  have i := eval_inv_1 ch hy
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hy
  have curve_point_vanishing_of_fiber_hypotheses := product_automorphism_inv c1 i'
  have u := mul_nonsing_inv _ a.1
  have e : mul_mem_both (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) G = (1 : transform_compatible D.n ℂ) := by
    rw [two_sided_mul_apply, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, i]
  have m := fun x hx G y a t => (((weighted_projectors_mul_inverse D).2.2 x hx).2.2.2 G y a t).2.1
  refine ⟨fun M => D.co D.y₀ y + Φ (mul_mem_both (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) M),
    analyticAt_const.add (analytic_at_of_det_ne_zero.comp_of_eq (ContinuousLinearMap.analyticAt _ _) e), fun Z => ?_, fun O hO => ?_⟩
  · have hf := (congrArg (HasFDerivAt Φ (fderiv ℂ Φ (1 : transform_compatible D.n ℂ))) e).mpr analytic_at_of_det_ne_zero.differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun ((hf.comp _ (mul_mem_both _ _).hasFDerivAt).const_add _).fderiv _).trans
      ((congrArg (fderiv ℂ Φ (1 : transform_compatible D.n ℂ)) (?_ : D.e2 _ * (_ * G) * (G⁻¹ * E D y) = ad D.L ℂ _)).trans (b _ rfl))
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, curve_point_vanishing_of_fiber_hypotheses.2, mul_assoc, i, mul_one]
  have t1 : Tendsto (fun M : transform_compatible D.n ℂ => D.e2 (-D.co D.y₀ y) * M * (G⁻¹ * E D y)) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' ((continuous_const.mul continuous_id).mul continuous_const) _ _ ((two_sided_mul_apply _ _ _).symm.trans e)
  have t2 : Tendsto (fun M : transform_compatible D.n ℂ => M * G⁻¹) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' (continuous_id.mul continuous_const) _ _ u
  filter_upwards [t1.eventually (h _ univ_mem), t2.eventually (h' O hO)] with M bracket_quadratic_form_le definable_formula_exists_arrays scaled_different_family
  have a1 := matrix_condition_mul_1 (matrix_condition_mul_1 curve_point_vanishing_of_fiber_hypotheses scaled_different_family) (matrix_condition_mul_1 (product_automorphism_inv a u) c1)
  have a2 := matrix_condition_mul_1 scaled_different_family (product_automorphism_inv a u)
  obtain ⟨z, -, mixed_anticommutator_eq_scaled_delta, y2⟩ := bracket_quadratic_form_le a1
  obtain ⟨y', o, t', -⟩ := definable_formula_exists_arrays a2
  refine ⟨y', o, nonsing_inv_mul_cancel_right _ M a.1 ▸ (m _ exists_bounded_polynomial_coefficients _ _ a t _ _ a2).1 t',
    (embedding_substitution_identity ch ((separable_extension_valuation_aux ch weighted_projectors_mul_inverse mixed_anticommutator_eq_scaled_delta.1 c1).1 ((m _ exists_bounded_polynomial_coefficients _ _ a1 mixed_anticommutator_eq_scaled_delta _ _ c1).2 ?_)) ?_ ?_).trans
      (congrArg (_ + ·) (y2.trans (congrArg Φ (two_sided_mul_apply _ _ _).symm)))⟩
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, i', one_mul]
    exact (separable_extension_valuation_aux ch weighted_projectors_mul_inverse hy a2).1 t'
  · rw [← mulVec_mulVec, shear_mul_vec_base (eventually_distance_bound_of_rationality ch mixed_anticommutator_eq_scaled_delta.1), mulVec_add, mulVec_smul, shear_mul_vec_base (eventually_distance_bound_of_rationality ch hy), shear_fixes_projected_vector (eventually_distance_bound_of_rationality ch hy) (eventually_distance_bound_of_rationality ch mixed_anticommutator_eq_scaled_delta.1),
      smul_add, add_assoc]
  · rw [mulVec_add, eventually_distance_bound_of_rationality ch hy, eventually_distance_bound_of_rationality ch mixed_anticommutator_eq_scaled_delta.1]
theorem exists_integral_curve_on_compact {γ : ℂ → transform_compatible D.n ℂ} (symmetric_shear_conjugation : γ 0 = 1) (ga : ∀ s, ProductFieldAutomorphism D (γ s)) (g_of_lefschetz_and_symmetric_operators : HasDerivAt (F := N.Mie_100 D.n) γ (ad D.L ℂ Z) 0)
    (hx : x ∈ D.X) : ∃ c : ℂ → complex_coordinate_condition D.n ℂ, D.co D.y₀ x = c 0 ∧ HasDerivAt c (V D Z (D.co D.y₀ x)) 0 ∧
      ∀ O ∈ 𝓝[D.X] x, ∀ᶠ s in 𝓝 0, ∃ x' ∈ O, real_pair_transform_condition D (γ s) x x' ∧ D.co D.y₀ x' = c s := by
  obtain ⟨c1, c2, -⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx
  obtain ⟨Φ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := theta_bound_of_reduced_periods ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap c1 c2
  have d1 := (mul_mem_both 1 (E D x)).hasFDerivAt.comp_hasDerivAt 0 g_of_lefschetz_and_symmetric_operators
  have e1 : E D x = 1 * γ 0 * E D x := by rw [symmetric_shear_conjugation, one_mul, one_mul]
  have t1 : Tendsto (fun s => 1 * γ s * E D x) (𝓝 0) (𝓝 (E D x)) :=
    d1.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 e1.symm))
  refine ⟨fun s => Φ (1 * γ s * E D x : transform_compatible D.n ℂ), ?_, (p1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 e1).congr_deriv
    ((congrArg (fderiv ℂ Φ (E D x)) (congrArg (· * E D x) (one_mul (ad D.L ℂ Z)))).trans (p2 Z)),
    fun O hO => (t1.eventually (projection_eq_of_bracket_eq_zero O hO)).mono fun s r => ?_⟩
  · obtain ⟨y', -, r1, r2⟩ := (projection_eq_of_bracket_eq_zero _ univ_mem).self_of_nhds c1
    exact ((((weighted_projectors_mul_inverse D).2.2 _ exists_bounded_polynomial_coefficients).2.2.2 _ _ c1 c2).1 _ r1 ▸ r2).trans (congrArg Φ e1)
  · obtain ⟨x', o, r1, r2⟩ := r (matrix_condition_mul_1 (matrix_condition_mul_1 N.AnalyticDerivatives.identity_product_field_automorphism (ga s)) c1)
    rw [one_mul] at r1
    exact ⟨x', o, (separable_extension_valuation_aux ch weighted_projectors_mul_inverse hx (ga s)).2 r1, r2⟩
theorem arithmeticAction_1 (hx : x ∈ D.X) (a : ProductFieldAutomorphism D G) (t : real_pair_transform_condition D G x y) : ∃ ψ : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
    (∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, real_pair_transform_condition D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x')) ∧ ∀ Z,
      fderiv ℂ ψ (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) = V D (G *ᵥ Z) (D.co D.y₀ y) ∧
      fderiv ℂ (fun ξ => D.automorphy_factor_pow_ne_zero_and_continuous (G * D.e2 ξ) D.y₀) (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) =
        (la D (G *ᵥ Z) (D.co D.y₀ y) - la D Z (D.co D.y₀ x)) * D.automorphy_factor_pow_ne_zero_and_continuous G x := by
  obtain ⟨Ψ, bracket_quadratic_form_le, -, eva_104⟩ := theta_bound_of_reduced_periods ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap (matrix_condition_mul_1 a (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse hx).1) ((separable_extension_valuation_aux ch weighted_projectors_mul_inverse hx a).1 t)
  have valuation_bound_polynomial_eval : theta_conjugation_relation (analytic_at_subalgebra (D.co D.y₀ x)) fun ξ => G * D.e2 ξ := (theta_conjugation_relation.const _).mul (local_section_family_1.e2 (analytic_germ_iff_analytic_at.2 analyticAt_id))
  obtain ⟨ψ, ana_103, mv⟩ : ∃ ψ : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
      ∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, real_pair_transform_condition D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x') := by
    refine ⟨_, bracket_quadratic_form_le.comp_of_eq valuation_bound_polynomial_eval.ana_103 rfl, fun O hO => ?_⟩
    filter_upwards [(valuation_bound_polynomial_eval.ana_103.continuousAt.tendsto.comp (tendsto_coordinate_within_domain ch hx)).eventually (eva_104 O hO), self_mem_nhdsWithin] with x' q h
    exact (q (matrix_condition_mul_1 a (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse h).1)).imp fun y' r => ⟨r.1, (separable_extension_valuation_aux ch weighted_projectors_mul_inverse h a).2 r.2.1, r.2.2⟩
  refine ⟨ψ, ana_103, mv, fun Z => ?_⟩
  obtain ⟨γ, symmetric_shear_conjugation, ga, g_of_lefschetz_and_symmetric_operators⟩ := has_100 Z
  have u := mul_nonsing_inv _ a.1
  have h_loc_15360 : G * γ 0 * G⁻¹ = 1 := by rw [symmetric_shear_conjugation, mul_one, u]
  have coordinate_mem_of_residue_derivation := fun s => matrix_condition_mul_1 (matrix_condition_mul_1 a (ga s)) (product_automorphism_inv a u)
  have valuation_derivation_estimate_1 : HasDerivAt (F := N.Mie_100 D.n) (fun s => (G * γ s * G⁻¹ : transform_compatible D.n ℂ)) (ad D.L ℂ (G *ᵥ Z)) 0 :=
    ((mul_mem_both G G⁻¹).hasFDerivAt.comp_hasDerivAt 0 g_of_lefschetz_and_symmetric_operators).congr_deriv
      (show G * ad D.L ℂ Z * G⁻¹ = _ by rw [a.2, mul_nonsing_inv_cancel_right _ _ a.1])
  obtain ⟨c, c0, cd, ce⟩ := exists_integral_curve_on_compact ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap symmetric_shear_conjugation ga g_of_lefschetz_and_symmetric_operators hx
  obtain ⟨c', -, h_loc_14641, h_mem_2274⟩ := exists_integral_curve_on_compact ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap (γ := fun s => G * γ s * G⁻¹) h_loc_15360 coordinate_mem_of_residue_derivation valuation_derivation_estimate_1 t.1
  have m := ((weighted_projectors_mul_inverse D).2.2 _ hx).2.2.2
  have ev : ∀ᶠ s in 𝓝 0, ψ (c s) = c' s ∧
      D.automorphy_factor_pow_ne_zero_and_continuous (G * D.e2 (c s)) D.y₀ * D.automorphy_factor_pow_ne_zero_and_continuous (γ s) x = D.automorphy_factor_pow_ne_zero_and_continuous (G * γ s * G⁻¹) y * D.automorphy_factor_pow_ne_zero_and_continuous G x := by
    filter_upwards [ce _ (mv _ univ_mem), h_mem_2274 _ univ_mem] with s ⟨x', ⟨y', _, s1, s2⟩, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ ⟨y'', _, det_102, dominates_ackermann_of_graded_generators⟩
    have inv_seven_mem_valuation_subring := ((m _ _ a t).2.1 _ _ (coordinate_mem_of_residue_derivation s)).1 det_102
    rw [nonsing_inv_mul_cancel_right _ _ a.1] at inv_seven_mem_valuation_subring
    rw [← determinant_product_equations_of_pos, ← s2, ← dominates_ackermann_of_graded_generators, ← automorphy_factor_at_base, ← automorphy_factor_cocycle ch weighted_projectors_mul_inverse hx (ga s) mul_vec_eq_zero_of_det_ne_zero, ← automorphy_factor_cocycle ch weighted_projectors_mul_inverse hx a t, nonsing_inv_mul_cancel_right _ _ a.1,
      (m _ _ (matrix_condition_mul_1 a (ga s)) inv_seven_mem_valuation_subring).1 y' (((m _ _ (ga s) mul_vec_eq_zero_of_det_ne_zero).2.1 _ _ a).1 s1)]
    exact ⟨rfl, rfl⟩
  refine ⟨(ana_103.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).unique
    (h_loc_14641.congr_of_eventuallyEq (ev.mono fun _ h => h.1)), ?_⟩
  have := ((((analytic_at_automorphy_factor_1 valuation_bound_polynomial_eval D.y₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).fun_mul
    (has_deriv_at_identity_curve ch weighted_projectors_mul_inverse symmetric_shear_conjugation g_of_lefschetz_and_symmetric_operators hx)).unique (((has_deriv_at_identity_curve ch weighted_projectors_mul_inverse (γ := fun s => G * γ s * G⁻¹) h_loc_15360 valuation_derivation_estimate_1 t.1).mul_const
      (D.automorphy_factor_pow_ne_zero_and_continuous G x)).congr_of_eventuallyEq (ev.mono fun _ h => h.2)))
  simp only [Function.comp_apply, ← c0, ← automorphy_factor_at_base] at this
  rw [symmetric_shear_conjugation, automorphy_factor_one ch weighted_projectors_mul_inverse hx] at this
  linear_combination this

end finite_scale_index.analytic_matrix_data.AnalyticContinuity_5
